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
def q11EdgeS000G025082P00U : Rat := ((10781234371574216556999 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082P00LogArgument : Rat := ((116285177393749461036362023479589785815886001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082P00AtanArgument : Rat := ((10781234371574216556999 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082P00U_exact : q11EdgeS000G025082X - pinnedEdge 0 = q11EdgeS000G025082P00U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (8 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (10781234371574216556999 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 0) = N3.frac (10781234371574216556999) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P00U = N3.frac (10781234371574216556999) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781234371574216556999 : Int) * 5001913114507205005000 = (10781234371574216556999 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 0) = q11EdgeS000G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P00LogArgument_exact : q11EdgeS000G025082P00U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P00LogArgument := by
  have hBridge1 : q11EdgeS000G025082P00U = N3.frac (10781234371574216556999) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781234371574216556999 : Int) * (10781234371574216556999 : Int) * (25019134805079167728249128057097050025000000 : Int) = (116235014574813292202759523479589785815886001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082P00U * q11EdgeS000G025082P00U) = N3.frac (116235014574813292202759523479589785815886001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00U ^ 2) = (q11EdgeS000G025082P00U * q11EdgeS000G025082P00U) := pow_two q11EdgeS000G025082P00U
  have hBridge8 : (q11EdgeS000G025082P00U ^ 2) = N3.frac (116235014574813292202759523479589785815886001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116235014574813292202759523479589785815886001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P00U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P00LogArgument = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 = (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P00U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P00AtanArgument_exact : q11EdgeS000G025082P00U / q11EdgeS000G025082Y = q11EdgeS000G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P00U = N3.frac (10781234371574216556999) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781234371574216556999 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (10781234371574216556999 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P00U / q11EdgeS000G025082Y) = N3.frac (10781234371574216556999) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P00AtanArgument = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781234371574216556999 : Int) * 223970576050000000000 = (10781234371574216556999 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P00U / q11EdgeS000G025082Y) = q11EdgeS000G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P00LogK : Int := 2
def q11EdgeS000G025082P00LogDown : Rat := ((1277591188489 : Rat) / 1099511627776)
def q11EdgeS000G025082P00LogUp : Rat := ((638795594245 : Rat) / 549755813888)
def q11EdgeS000G025082P00LogY : Rat := ((178079560713 : Rat) / 2377102816265)
theorem q11EdgeS000G025082P00LogK_exact : logRed q11EdgeS000G025082P00LogArgument = q11EdgeS000G025082P00LogK := by
  have hBridge1 : q11EdgeS000G025082P00LogArgument = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4534135636789905829431150077000923744885999 : Int) * 116285177393749461036362023479589785815886001 + (21073980813453113142309312497592141027133877 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P00LogArgument.num = (116285177393749461036362023479589785815886001 : Int) ∧ q11EdgeS000G025082P00LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-4534135636789905829431150077000923744885999) (21073980813453113142309312497592141027133877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116285177393749461036362023479589785815886001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116285177393749461036362023479589785815886001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116285177393749461036362023479589785815886001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116285177393749461036362023479589785815886001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P00LogArgument / pow2z (2 : Int)) = N3.frac (116285177393749461036362023479589785815886001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100076539220316670912996512228388200100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100076539220316670912996512228388200099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116285177393749461036362023479589785815886001 : Int) * 3 ≤ (4 : Int) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51450624700018300542899978474783442952341997 rfl
  have hBridge42 : (q11EdgeS000G025082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100076539220316670912996512228388200100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100076539220316670912996512228388200099999999 rfl
  have hInt45 : (2 : Int) * 100076539220316670912996512228388200100000000 ≤ (116285177393749461036362023479589785815886001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148702453740615041283093045981992957247658003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116285177393749461036362023479589785815886001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G025082P00LogDown_exact : rdn (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK) = q11EdgeS000G025082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogArgument = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116285177393749461036362023479589785815886001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK) = N3.frac (116285177393749461036362023479589785815886001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277591188489 : Int) * 100076539220316670912996512228388200100000000 ≤ (116285177393749461036362023479589785815886001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71990185337985587094594544545464550261163776 rfl
  have hInt18 : (116285177393749461036362023479589785815886001 : Int) * 1099511627776 < ((1277591188489 : Int)+1) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28086353882331083818401967682923649838836223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK)) = N3.frac (1277591188489) 1099511627776 := root129_rdn_cert (1277591188489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P00LogDown = N3.frac (1277591188489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277591188489 : Int) * 1099511627776 = (1277591188489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK)) = q11EdgeS000G025082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P00LogUp_exact : rup (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK) = q11EdgeS000G025082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogArgument = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116285177393749461036362023479589785815886001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (116285177393749461036362023479589785815886001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK) = N3.frac (116285177393749461036362023479589785815886001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277591188490 : Int)-1) * 100076539220316670912996512228388200100000000 < (116285177393749461036362023479589785815886001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71990185337985587094594544545464550261163775 rfl
  have hInt18 : (116285177393749461036362023479589785815886001 : Int) * 1099511627776 ≤ (1277591188490 : Int) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28086353882331083818401967682923649838836224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK)) = N3.frac (1277591188490) 1099511627776 := root129_rup_cert (1277591188490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P00LogUp = N3.frac (638795594245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277591188490 : Int) * 549755813888 = (638795594245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P00LogArgument / pow2z q11EdgeS000G025082P00LogK)) = q11EdgeS000G025082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P00LogY_exact : logCoordinate q11EdgeS000G025082P00LogDown = q11EdgeS000G025082P00LogY := by
  have hBridge1 : q11EdgeS000G025082P00LogDown = N3.frac (1277591188489) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277591188489 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178079560713 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P00LogDown - (1 : Rat)) = N3.frac (178079560713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277591188489 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377102816265 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P00LogDown + (1 : Rat)) = N3.frac (2377102816265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178079560713 : Int) * 1099511627776 * (2377102816265 : Int) = (178079560713 : Int) * 1099511627776 * (2377102816265 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P00LogDown - (1 : Rat)) / (q11EdgeS000G025082P00LogDown + (1 : Rat))) = N3.frac (178079560713) (2377102816265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P00LogDown = ((q11EdgeS000G025082P00LogDown - (1 : Rat)) / (q11EdgeS000G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P00LogDown = N3.frac (178079560713) (2377102816265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt23 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178079560713 : Int) * 2377102816265 = (178079560713 : Int) * 2377102816265 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P00LogDown = q11EdgeS000G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P00LogH0 : Rat := ((444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868 : Rat) / 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125)
def q11EdgeS000G025082P00LogH1 : Rat := ((78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941 : Rat) / 235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375)
def q11EdgeS000G025082P00LogH2 : Rat := ((2789674949185468939321917256336467660162001836617845776045320692597379224288 : Rat) / 13892439833924124880383904611656441727003111760058237482015062562262783328125)
def q11EdgeS000G025082P00LogH3 : Rat := ((352764442741742278015107870646794054457345070258327 : Rat) / 2458570076381585159412930771811784435861069761398125)
def q11EdgeS000G025082P00LogH4 : Rat := ((62442206759538553311667796 : Rat) / 559411162110404440506472275)
def q11EdgeS000G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P00LogP1 : Rat := ((31712329943735053068369 : Rat) / 5650617799094994348550225)
def q11EdgeS000G025082P00LogP2 : Rat := ((1005671870460314874109004832759252681788320161 : Rat) / 31929481511449157914453646387166031634559347550625)
def q11EdgeS000G025082P00LogP3 : Rat := ((31892198171170682769569515344502670088271534601774777523489194087409 : Rat) / 180421296544469154290700059891642100350689763117639447818377435873542640625)
def q11EdgeS000G025082P00LogP4 : Rat := ((1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921 : Rat) / 1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625)
def q11EdgeS000G025082P00LogP5 : Rat := ((32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849 : Rat) / 5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625)
def q11EdgeS000G025082P00LogP6 : Rat := ((1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281 : Rat) / 32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625)
theorem q11EdgeS000G025082P00LogH6_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 6 0 = q11EdgeS000G025082P00LogH6 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P00LogH5_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 5 1 = q11EdgeS000G025082P00LogH5 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5650617799094994348550225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH6)) = q11EdgeS000G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 5 0 q11EdgeS000G025082P00LogH6 q11EdgeS000G025082P00LogH5 q11EdgeS000G025082P00LogH6_exact hBridge32
theorem q11EdgeS000G025082P00LogH4_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 4 2 = q11EdgeS000G025082P00LogH4 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH4 = N3.frac (62442206759538553311667796) (559411162110404440506472275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62156795790044937834052475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (1 : Int) * (62156795790044937834052475 : Int) = (31712329943735053068369 : Int) * 5650617799094994348550225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH5) = N3.frac (31712329943735053068369) (62156795790044937834052475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62156795790044937834052475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559411162110404440506472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62156795790044937834052475 + (31712329943735053068369 : Int) * 9) * (559411162110404440506472275 : Int) = (62442206759538553311667796 : Int) * 9 * 62156795790044937834052475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH5)) = N3.frac (62442206759538553311667796) (559411162110404440506472275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559411162110404440506472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559411162110404440506472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62442206759538553311667796 : Int) * 559411162110404440506472275 = (62442206759538553311667796 : Int) * 559411162110404440506472275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH5)) = q11EdgeS000G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 4 1 q11EdgeS000G025082P00LogH5 q11EdgeS000G025082P00LogH4 q11EdgeS000G025082P00LogH5_exact hBridge32
theorem q11EdgeS000G025082P00LogH3_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 3 3 = q11EdgeS000G025082P00LogH3 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH3 = N3.frac (352764442741742278015107870646794054457345070258327) (2458570076381585159412930771811784435861069761398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH4 = N3.frac (62442206759538553311667796) (559411162110404440506472275) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559411162110404440506472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351224296625940737058990110258826347980152823056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (62442206759538553311667796 : Int) * (351224296625940737058990110258826347980152823056875 : Int) = (220020873685934422302537198281100925313178171636 : Int) * 5650617799094994348550225 * 559411162110404440506472275 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH4) = N3.frac (220020873685934422302537198281100925313178171636) (351224296625940737058990110258826347980152823056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351224296625940737058990110258826347980152823056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2458570076381585159412930771811784435861069761398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351224296625940737058990110258826347980152823056875 + (220020873685934422302537198281100925313178171636 : Int) * 7) * (2458570076381585159412930771811784435861069761398125 : Int) = (352764442741742278015107870646794054457345070258327 : Int) * 7 * 351224296625940737058990110258826347980152823056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH4)) = N3.frac (352764442741742278015107870646794054457345070258327) (2458570076381585159412930771811784435861069761398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2458570076381585159412930771811784435861069761398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2458570076381585159412930771811784435861069761398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352764442741742278015107870646794054457345070258327 : Int) * 2458570076381585159412930771811784435861069761398125 = (352764442741742278015107870646794054457345070258327 : Int) * 2458570076381585159412930771811784435861069761398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH4)) = q11EdgeS000G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 3 2 q11EdgeS000G025082P00LogH4 q11EdgeS000G025082P00LogH3 q11EdgeS000G025082P00LogH4_exact hBridge32
theorem q11EdgeS000G025082P00LogH2_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 2 4 = q11EdgeS000G025082P00LogH2 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH2 = N3.frac (2789674949185468939321917256336467660162001836617845776045320692597379224288) (13892439833924124880383904611656441727003111760058237482015062562262783328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH3 = N3.frac (352764442741742278015107870646794054457345070258327) (2458570076381585159412930771811784435861069761398125) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2458570076381585159412930771811784435861069761398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (352764442741742278015107870646794054457345070258327 : Int) * (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) = (11186982400643963245136334005179314761379484606198279642308180144822558663 : Int) * 5650617799094994348550225 * 2458570076381585159412930771811784435861069761398125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH3) = N3.frac (11186982400643963245136334005179314761379484606198279642308180144822558663) (13892439833924124880383904611656441727003111760058237482015062562262783328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13892439833924124880383904611656441727003111760058237482015062562262783328125 + (11186982400643963245136334005179314761379484606198279642308180144822558663 : Int) * 5) * (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) = (2789674949185468939321917256336467660162001836617845776045320692597379224288 : Int) * 5 * 13892439833924124880383904611656441727003111760058237482015062562262783328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH3)) = N3.frac (2789674949185468939321917256336467660162001836617845776045320692597379224288) (13892439833924124880383904611656441727003111760058237482015062562262783328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2789674949185468939321917256336467660162001836617845776045320692597379224288 : Int) * 13892439833924124880383904611656441727003111760058237482015062562262783328125 = (2789674949185468939321917256336467660162001836617845776045320692597379224288 : Int) * 13892439833924124880383904611656441727003111760058237482015062562262783328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH3)) = q11EdgeS000G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 2 3 q11EdgeS000G025082P00LogH3 q11EdgeS000G025082P00LogH2 q11EdgeS000G025082P00LogH3_exact hBridge32
theorem q11EdgeS000G025082P00LogH1_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 1 5 = q11EdgeS000G025082P00LogH1 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH1 = N3.frac (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941) (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH2 = N3.frac (2789674949185468939321917256336467660162001836617845776045320692597379224288) (13892439833924124880383904611656441727003111760058237482015062562262783328125) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13892439833924124880383904611656441727003111760058237482015062562262783328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (2789674949185468939321917256336467660162001836617845776045320692597379224288 : Int) * (78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125 : Int) = (88467092424341909236105799825404089019728649535670121845465456483838306591212767078724787449346272 : Int) * 5650617799094994348550225 * 13892439833924124880383904611656441727003111760058237482015062562262783328125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH2) = N3.frac (88467092424341909236105799825404089019728649535670121845465456483838306591212767078724787449346272) (78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125 + (88467092424341909236105799825404089019728649535670121845465456483838306591212767078724787449346272 : Int) * 3) * (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 : Int) = (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941 : Int) * 3 * 78500867798427967336392855583847621116197813036576614237301406780231855502006682602116544394217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH2)) = N3.frac (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941) (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941 : Int) * 235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 = (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941 : Int) * 235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH2)) = q11EdgeS000G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 1 4 q11EdgeS000G025082P00LogH2 q11EdgeS000G025082P00LogH1 q11EdgeS000G025082P00LogH2_exact hBridge32
theorem q11EdgeS000G025082P00LogH0_exact : hsum (q11EdgeS000G025082P00LogY ^ 2) 0 6 = q11EdgeS000G025082P00LogH0 := by
  have hBridge1 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt2 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge6 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge8 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P00LogH0 = N3.frac (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868) (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P00LogH1 = N3.frac (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941) (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375) := rfl
  have hInt19 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31712329943735053068369 : Int) * (78766269075700993064101172983323833383256998985183624602837803149683370421780320903352718756565616941 : Int) * (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) = (832620637788548307943201079623943665123282717726296547766932896676417541661928861323628158233988142594611406486655845879743 : Int) * 5650617799094994348550225 * 235502603395283902009178566751542863348593439109729842711904220340695566506020047806349633182652734375 := rfl
  have hBridge23 : ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH1) = N3.frac (832620637788548307943201079623943665123282717726296547766932896676417541661928861323628158233988142594611406486655845879743) (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 + (832620637788548307943201079623943665123282717726296547766932896676417541661928861323628158233988142594611406486655845879743 : Int) * 1) * (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) = (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868 : Int) * 1 * 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH1)) = N3.frac (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868) (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868 : Int) * 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 = (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868 : Int) * 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P00LogY ^ 2) * q11EdgeS000G025082P00LogH1)) = q11EdgeS000G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 0 5 q11EdgeS000G025082P00LogH1 q11EdgeS000G025082P00LogH0 q11EdgeS000G025082P00LogH1_exact hBridge32
theorem q11EdgeS000G025082P00LogP0_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P00LogP0 := by
  have hBridge1 : q11EdgeS000G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P00LogP1_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P00LogP1 := by
  have hBridge1 : q11EdgeS000G025082P00LogP1 = N3.frac (31712329943735053068369) (5650617799094994348550225) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31712329943735053068369 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 1 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP0 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31712329943735053068369 : Int) * 5650617799094994348550225 = (31712329943735053068369 : Int) * 5650617799094994348550225 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP0 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 0 q11EdgeS000G025082P00LogP0 q11EdgeS000G025082P00LogP1 q11EdgeS000G025082P00LogP0_exact hBridge19
theorem q11EdgeS000G025082P00LogP2_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P00LogP2 := by
  have hBridge1 : q11EdgeS000G025082P00LogP2 = N3.frac (1005671870460314874109004832759252681788320161) (31929481511449157914453646387166031634559347550625) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP1 = N3.frac (31712329943735053068369) (5650617799094994348550225) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31929481511449157914453646387166031634559347550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31712329943735053068369 : Int) * (31712329943735053068369 : Int) * (31929481511449157914453646387166031634559347550625 : Int) = (1005671870460314874109004832759252681788320161 : Int) * 5650617799094994348550225 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP1 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (1005671870460314874109004832759252681788320161) (31929481511449157914453646387166031634559347550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31929481511449157914453646387166031634559347550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31929481511449157914453646387166031634559347550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005671870460314874109004832759252681788320161 : Int) * 31929481511449157914453646387166031634559347550625 = (1005671870460314874109004832759252681788320161 : Int) * 31929481511449157914453646387166031634559347550625 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP1 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 1 q11EdgeS000G025082P00LogP1 q11EdgeS000G025082P00LogP2 q11EdgeS000G025082P00LogP1_exact hBridge19
theorem q11EdgeS000G025082P00LogP3_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P00LogP3 := by
  have hBridge1 : q11EdgeS000G025082P00LogP3 = N3.frac (31892198171170682769569515344502670088271534601774777523489194087409) (180421296544469154290700059891642100350689763117639447818377435873542640625) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP2 = N3.frac (1005671870460314874109004832759252681788320161) (31929481511449157914453646387166031634559347550625) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (31929481511449157914453646387166031634559347550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180421296544469154290700059891642100350689763117639447818377435873542640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1005671870460314874109004832759252681788320161 : Int) * (31712329943735053068369 : Int) * (180421296544469154290700059891642100350689763117639447818377435873542640625 : Int) = (31892198171170682769569515344502670088271534601774777523489194087409 : Int) * 31929481511449157914453646387166031634559347550625 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP2 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (31892198171170682769569515344502670088271534601774777523489194087409) (180421296544469154290700059891642100350689763117639447818377435873542640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180421296544469154290700059891642100350689763117639447818377435873542640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180421296544469154290700059891642100350689763117639447818377435873542640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31892198171170682769569515344502670088271534601774777523489194087409 : Int) * 180421296544469154290700059891642100350689763117639447818377435873542640625 = (31892198171170682769569515344502670088271534601774777523489194087409 : Int) * 180421296544469154290700059891642100350689763117639447818377435873542640625 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP2 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 2 q11EdgeS000G025082P00LogP2 q11EdgeS000G025082P00LogP3 q11EdgeS000G025082P00LogP2_exact hBridge19
theorem q11EdgeS000G025082P00LogP4_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P00LogP4 := by
  have hBridge1 : q11EdgeS000G025082P00LogP4 = N3.frac (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921) (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP3 = N3.frac (31892198171170682769569515344502670088271534601774777523489194087409) (180421296544469154290700059891642100350689763117639447818377435873542640625) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (180421296544469154290700059891642100350689763117639447818377435873542640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31892198171170682769569515344502670088271534601774777523489194087409 : Int) * (31712329943735053068369 : Int) * (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 : Int) = (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921 : Int) * 180421296544469154290700059891642100350689763117639447818377435873542640625 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP3 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921) (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921 : Int) * 1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 = (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921 : Int) * 1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP3 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 3 q11EdgeS000G025082P00LogP3 q11EdgeS000G025082P00LogP4 q11EdgeS000G025082P00LogP3_exact hBridge19
theorem q11EdgeS000G025082P00LogP5_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P00LogP5 := by
  have hBridge1 : q11EdgeS000G025082P00LogP5 = N3.frac (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849) (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP4 = N3.frac (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921) (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011375911035148340679924731326058776318964755611120165788984660226792057072651958239065921 : Int) * (31712329943735053068369 : Int) * (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 : Int) = (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849 : Int) * 1019491789589973601771335786803215858651919649825670314770148140003011110415671202624890186937890625 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP4 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849) (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849 : Int) * 5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 = (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849 : Int) * 5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP4 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 4 q11EdgeS000G025082P00LogP4 q11EdgeS000G025082P00LogP5 q11EdgeS000G025082P00LogP4_exact hBridge19
theorem q11EdgeS000G025082P00LogP6_exact : (q11EdgeS000G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P00LogP6 := by
  have hBridge1 : q11EdgeS000G025082P00LogP6 = N3.frac (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281) (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625) := rfl
  have hBridge2 : q11EdgeS000G025082P00LogP5 = N3.frac (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849) (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625) := rfl
  have hBridge3 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hInt4 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge8 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge10 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge9.trans hBridge8
  have hInt11 : (5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32073086587892253816271620591041461445919032775869099775978664547678144078620402038655285948738814358275510952849 : Int) * (31712329943735053068369 : Int) * (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 : Int) = (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281 : Int) * 5760758452288313704513650524480543754528677046912478639656462028307632935476949504887789493835872092484277614525088369140625 * 5650617799094994348550225 := rfl
  have hBridge15 : (q11EdgeS000G025082P00LogP5 * (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281) (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281 : Int) * 32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 = (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281 : Int) * 32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 := rfl
  have hBridge19 : (q11EdgeS000G025082P00LogP5 * (q11EdgeS000G025082P00LogY ^ 2)) = q11EdgeS000G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00LogY ^ 2) 5 q11EdgeS000G025082P00LogP5 q11EdgeS000G025082P00LogP6 q11EdgeS000G025082P00LogP5_exact hBridge19
def q11EdgeS000G025082P00LogPositive : QI := ⟨((844647402907 : Rat) / 549755813888), ((211161850727 : Rat) / 137438953472)⟩
theorem q11EdgeS000G025082P00LogPositive_exact : logPos q11EdgeS000G025082P00LogArgument q11EdgeS000G025082P00LogK = q11EdgeS000G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P00LogArgument q11EdgeS000G025082P00LogK q11EdgeS000G025082P00LogDown q11EdgeS000G025082P00LogUp q11EdgeS000G025082P00LogY q11EdgeS000G025082P00LogH0 q11EdgeS000G025082P00LogP6 q11EdgeS000G025082P00LogPositive
    q11EdgeS000G025082P00LogDown_exact q11EdgeS000G025082P00LogUp_exact q11EdgeS000G025082P00LogY_exact q11EdgeS000G025082P00LogH0_exact q11EdgeS000G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00LogDown = N3.frac (1277591188489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P00LogUp = N3.frac (638795594245) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P00LogY = N3.frac (178079560713) (2377102816265) := rfl
  have hBridge7 : q11EdgeS000G025082P00LogH0 = N3.frac (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868) (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125) := rfl
  have hBridge8 : q11EdgeS000G025082P00LogP6 = N3.frac (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281) (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277591188489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277591188488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377102816265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377102816264 rfl
  have hInt15 : (0 : Int) * 2377102816265 ≤ (178079560713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178079560713 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178079560713 : Int) * (444411021463988703555494291464625812763831415329987151801314509076364153573387040737683419183596139263883987724918460269707868 : Int) * (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) = (79140519478322722477956804641599750115903686856753165928712134432272179839568833422093698753478637575715231720248163688573920634279789884 : Int) * 2377102816265 * 443578400826200155247551090385001869098708132612260855253547576179687736031725111876359791025362151121289376318431804423828125 := rfl
  have hBridge21 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0) = N3.frac (79140519478322722477956804641599750115903686856753165928712134432272179839568833422093698753478637575715231720248163688573920634279789884) (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (79140519478322722477956804641599750115903686856753165928712134432272179839568833422093698753478637575715231720248163688573920634279789884 : Int) * (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) = (158281038956645444955913609283199500231807373713506331857424268864544359679137666844187397506957275151430463440496327377147841268559579768 : Int) * 1 * 1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) = N3.frac (158281038956645444955913609283199500231807373713506331857424268864544359679137666844187397506957275151430463440496327377147841268559579768) (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77379080633657674298013314350832515095169613311727249227620175880646652402091629518058836175416542872323579542557372475991811145625920846127525900368131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178079560713 : Int) * (1017112304189222642664001356062436900060879445800912861069262057115513087486751701000775462938335016543560372573475291870969924332333281 : Int) * (77379080633657674298013314350832515095169613311727249227620175880646652402091629518058836175416542872323579542557372475991811145625920846127525900368131103515625 : Int) = (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 2377102816265 * 32551844246787277194750791079885522065276940029685640707159669232098263626635487380197707030802722547934105878975507645043865708705338740097900390625 := rfl
  have hBridge31 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) = N3.frac (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353) (77379080633657674298013314350832515095169613311727249227620175880646652402091629518058836175416542872323579542557372475991811145625920846127525900368131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377102816265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178079560713 : Int) * (178079560713 : Int) * (5650617799094994348550225 : Int) = (31712329943735053068369 : Int) * 2377102816265 * 2377102816265 := rfl
  have hBridge36 : (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) = N3.frac (31712329943735053068369) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082P00LogY ^ 2) = (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogY) := pow_two q11EdgeS000G025082P00LogY
  have hBridge38 : (q11EdgeS000G025082P00LogY ^ 2) = N3.frac (31712329943735053068369) (5650617799094994348550225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5650617799094994348550225 - (31712329943735053068369 : Int) * 1) * (5650617799094994348550225 : Int) = (5618905469151259295481856 : Int) * 1 * 5650617799094994348550225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2)) = N3.frac (5618905469151259295481856) (5650617799094994348550225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77379080633657674298013314350832515095169613311727249227620175880646652402091629518058836175416542872323579542557372475991811145625920846127525900368131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5650617799094994348550225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76944814678492480758900351121608403907872092744889338598876335888240440305713600960813569640400335448990012343131973299814071644333674186968335279718400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5618905469151259295481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 5650617799094994348550225 * (76944814678492480758900351121608403907872092744889338598876335888240440305713600960813569640400335448990012343131973299814071644333674186968335279718400000000000 : Int) = (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 77379080633657674298013314350832515095169613311727249227620175880646652402091629518058836175416542872323579542557372475991811145625920846127525900368131103515625 * (5618905469151259295481856 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))) = N3.frac (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353) (76944814678492480758900351121608403907872092744889338598876335888240440305713600960813569640400335448990012343131973299814071644333674186968335279718400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76944814678492480758900351121608403907872092744889338598876335888240440305713600960813569640400335448990012343131973299814071644333674186968335279718400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) = (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 1 * 76944814678492480758900351121608403907872092744889338598876335888240440305713600960813569640400335448990012343131973299814071644333674186968335279718400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2)))) = N3.frac (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353) (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G025082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G025082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G025082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G025082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638795594245 : Int) * 1099511627776 - (1277591188489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277591188489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277591188489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277591188489 : Int) = (1 : Int) * 1099511627776 * (1277591188489 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) / q11EdgeS000G025082P00LogDown) = N3.frac (1) (1277591188489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((158281038956645444955913609283199500231807373713506331857424268864544359679137666844187397506957275151430463440496327377147841268559579768 : Int) * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 - (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125) * (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) = (5775105165301368373071049760738431596317934992064245094944390037994597466943545818466672467212517561366011694988359056212202713414459159621543956067464667339799 : Int) * 1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) = N3.frac (5775105165301368373071049760738431596317934992064245094944390037994597466943545818466672467212517561366011694988359056212202713414459159621543956067464667339799) (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5775105165301368373071049760738431596317934992064245094944390037994597466943545818466672467212517561366011694988359056212202713414459159621543956067464667339799 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000) * (375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000 : Int) = (577238149593807872319231284720131932761908365232262700106611864988608837639328916902099698556422332941735506401667820297180692990551574773578744842902687781592927076447 : Int) * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogK : Rat) * L2.lo)) = N3.frac (577238149593807872319231284720131932761908365232262700106611864988608837639328916902099698556422332941735506401667820297180692990551574773578744842902687781592927076447) (375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((158281038956645444955913609283199500231807373713506331857424268864544359679137666844187397506957275151430463440496327377147841268559579768 : Int) * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 + (181126912325803997834558333546435062563122894664677454753606186598209286517243080121523616912407911953702818776879093292141784002336760502789989353 : Int) * 1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125) * (7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000 : Int) = (1155021033060346125379140273746820142597005572437874268146743878580820935863348447407941390674552121719967302162453292369951294320208688637909725917694049463701 : Int) * 1054431465838285391837533915198659506151827979305864370292025463968900347009295678827617057722795241471955504044569639724227521609814453125 * 38472407339246240379450175560804201953936046372444669299438167944120220152856800480406784820200167724495006171565986649907035822166837093484167639859200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) = N3.frac (1155021033060346125379140273746820142597005572437874268146743878580820935863348447407941390674552121719967302162453292369951294320208688637909725917694049463701) (7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277591188489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1155021033060346125379140273746820142597005572437874268146743878580820935863348447407941390674552121719967302162453292369951294320208688637909725917694049463701 : Int) * 1277591188489 + (1 : Int) * 7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000) * (157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000 : Int) = (23571857817680995366325638972045905788365465905572538487736308338528544530936131819136988036054314292237866950861790146803234717505088559430374507760286723749 : Int) * 7694481467849248075890035112160840390787209274488933859887633588824044030571360096081356964040033544899001234313197329981407164433367418696833527971840000000000 * 1277591188489 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) / q11EdgeS000G025082P00LogDown)) = N3.frac (23571857817680995366325638972045905788365465905572538487736308338528544530936131819136988036054314292237866950861790146803234717505088559430374507760286723749) (157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23571857817680995366325638972045905788365465905572538487736308338528544530936131819136988036054314292237866950861790146803234717505088559430374507760286723749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000) * (7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000 : Int) = (11780370399879703766191996204845507357583291036692110915452792684256084633291207729568945147900221208232381045349163875883865347367247442512989345880774570113358989937 : Int) * 157030234037739756650817043105323273281371617846712935916074154873960082256558369307782795184490480508142882332922394489416472743538110585649663836160000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) / q11EdgeS000G025082P00LogDown)) + ((q11EdgeS000G025082P00LogK : Rat) * L2.hi)) = N3.frac (11780370399879703766191996204845507357583291036692110915452792684256084633291207729568945147900221208232381045349163875883865347367247442512989345880774570113358989937) (7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689294805814 : Int) * 375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000 ≤ (577238149593807872319231284720131932761908365232262700106611864988608837639328916902099698556422332941735506401667820297180692990551574773578744842902687781592927076447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181718320592548889654582583741279502002294058859512518718973077284805665211461266931488617380180653431822853124370028878683721402069204726989972592745620032705760591872 rfl
  have hInt114 : (577238149593807872319231284720131932761908365232262700106611864988608837639328916902099698556422332941735506401667820297180692990551574773578744842902687781592927076447 : Int) * 1099511627776 < ((1689294805814 : Int)+1) * 375707102922326566205568120710978534706406702855904973627325858829299024930242192191472508009767262934521544644199088377998396700848018491056324608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193988782329777676550985536969699032704112643996392454908352781544493359718780925259983890629586609502698691519829059499314675298778813764066352015254379967294239408127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogK : Rat) * L2.lo))) = N3.frac (1689294805814) 1099511627776 := root129_rdn_cert (1689294805814 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689294805816 : Int)-1) * 7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000 < (11780370399879703766191996204845507357583291036692110915452792684256084633291207729568945147900221208232381045349163875883865347367247442512989345880774570113358989937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2719169769808038658886632816732720407995489679565496988843460494633239150702867667216624556988860973613927704445511203451910715080446796810499529045983868674073690111 rfl
  have hInt118 : (11780370399879703766191996204845507357583291036692110915452792684256084633291207729568945147900221208232381045349163875883865347367247442512989345880774570113358989937 : Int) * 1099511627776 ≤ (1689294805816 : Int) * 7667491896374011555215675932877112953191973527671530074027058343455082141433514126356581796117699243561664176412226293428538708180571805939924992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4948322126565972896329043116144392545196483848106033085183597848821842990730646459139957239128838269947736471966715089976627993100125009129425462954016131325926309888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) / q11EdgeS000G025082P00LogDown)) + ((q11EdgeS000G025082P00LogK : Rat) * L2.hi))) = N3.frac (1689294805816) 1099511627776 := root129_rup_cert (1689294805816 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082P00LogPositive.lo = N3.frac (844647402907) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G025082P00LogPositive.hi = N3.frac (211161850727) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689294805814 : Int) * 549755813888 = (844647402907 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogK : Rat) * L2.lo))) = q11EdgeS000G025082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689294805816 : Int) * 137438953472 = (211161850727 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P00LogY * q11EdgeS000G025082P00LogP6) / ((1 : Rat) - (q11EdgeS000G025082P00LogY ^ 2))))) + ((q11EdgeS000G025082P00LogUp - q11EdgeS000G025082P00LogDown) / q11EdgeS000G025082P00LogDown)) + ((q11EdgeS000G025082P00LogK : Rat) * L2.hi))) = q11EdgeS000G025082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082P00LogValue : QI := ⟨((844647402907 : Rat) / 549755813888), ((211161850727 : Rat) / 137438953472)⟩
theorem q11EdgeS000G025082P00LogValue_exact : logI q11EdgeS000G025082P00LogArgument = q11EdgeS000G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P00LogArgument q11EdgeS000G025082P00LogK q11EdgeS000G025082P00LogPositive q11EdgeS000G025082P00LogValue q11EdgeS000G025082P00LogK_exact q11EdgeS000G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00LogArgument = N3.frac (116285177393749461036362023479589785815886001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (116285177393749461036362023479589785815886001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116285177393749461036362023479589785815886000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P00LogPositive.lo = N3.frac (844647402907) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G025082P00LogPositive.hi = N3.frac (211161850727) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G025082P00LogValue.lo = N3.frac (844647402907) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G025082P00LogValue.hi = N3.frac (211161850727) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844647402907 : Int) * 549755813888 = (844647402907 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G025082P00LogPositive.lo = q11EdgeS000G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (211161850727 : Int) * 137438953472 = (211161850727 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G025082P00LogPositive.hi = q11EdgeS000G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P00AtanMagnitude : Rat := ((10781234371574216556999 : Rat) / 223970576050000000000)
def q11EdgeS000G025082P00AtanReduced : Rat := ((223970576050000000000 : Rat) / 10781234371574216556999)
def q11EdgeS000G025082P00AtanRatio : Rat := ((223970576050000000000 : Rat) / 10781234371574216556999)
def q11EdgeS000G025082P00AtanDown : Rat := ((22841378283 : Rat) / 1099511627776)
def q11EdgeS000G025082P00AtanUp : Rat := ((5710344571 : Rat) / 274877906944)
def q11EdgeS000G025082P00AtanIndex : Nat := 0
theorem q11EdgeS000G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P00AtanArgument = q11EdgeS000G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P00AtanArgument = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (10781234371574216556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781234371574216556999 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P00AtanMagnitude = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781234371574216556999 : Int) * 223970576050000000000 = (10781234371574216556999 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P00AtanArgument = q11EdgeS000G025082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P00AtanMagnitude = q11EdgeS000G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P00AtanMagnitude = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (10781234371574216556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10557263795524216556998 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (10781234371574216556999 : Int) = (223970576050000000000 : Int) * 1 * (10781234371574216556999 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P00AtanMagnitude) = N3.frac (223970576050000000000) (10781234371574216556999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P00AtanReduced = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hInt14 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 10781234371574216556999 = (223970576050000000000 : Int) * 10781234371574216556999 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P00AtanMagnitude) = q11EdgeS000G025082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P00AtanIndex_exact : atIdx q11EdgeS000G025082P00AtanReduced = q11EdgeS000G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P00AtanReduced = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781234371574216556999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781234371574216556998 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 10781234371574216556999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8989469763174216556998 rfl
  have hBridge13 : q11EdgeS000G025082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P00AtanIndex]
theorem q11EdgeS000G025082P00AtanRatio_exact : (q11EdgeS000G025082P00AtanReduced - (q11EdgeS000G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P00AtanReduced * ((q11EdgeS000G025082P00AtanIndex : Rat) / 4)) = q11EdgeS000G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P00AtanReduced = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 10781234371574216556999) * (10781234371574216556999 : Int) = (223970576050000000000 : Int) * 10781234371574216556999 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P00AtanReduced - ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (10781234371574216556999) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781234371574216556999 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P00AtanReduced * ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P00AtanReduced * ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (10781234371574216556999 : Int) = (223970576050000000000 : Int) * 10781234371574216556999 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P00AtanReduced - ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P00AtanReduced * ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (10781234371574216556999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P00AtanRatio = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hInt35 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781234371574216556999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 10781234371574216556999 = (223970576050000000000 : Int) * 10781234371574216556999 := rfl
  have hBridge38 : ((q11EdgeS000G025082P00AtanReduced - ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P00AtanReduced * ((q11EdgeS000G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P00AtanDown_exact : rdn q11EdgeS000G025082P00AtanRatio = q11EdgeS000G025082P00AtanDown := by
  have hBridge1 : q11EdgeS000G025082P00AtanRatio = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hInt2 : 0 < (10781234371574216556999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22841378283 : Int) * 10781234371574216556999 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7855437777024009747283 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((22841378283 : Int)+1) * 10781234371574216556999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925796594550206809715 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P00AtanRatio) = N3.frac (22841378283) 1099511627776 := root129_rdn_cert (22841378283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22841378283 : Int) * 1099511627776 = (22841378283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P00AtanRatio) = q11EdgeS000G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P00AtanUp_exact : rup q11EdgeS000G025082P00AtanRatio = q11EdgeS000G025082P00AtanUp := by
  have hBridge1 : q11EdgeS000G025082P00AtanRatio = N3.frac (223970576050000000000) (10781234371574216556999) := rfl
  have hInt2 : 0 < (10781234371574216556999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22841378284 : Int)-1) * 10781234371574216556999 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7855437777024009747282 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (22841378284 : Int) * 10781234371574216556999 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2925796594550206809716 rfl
  have hBridge5 : (rup q11EdgeS000G025082P00AtanRatio) = N3.frac (22841378284) 1099511627776 := root129_rup_cert (22841378284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P00AtanUp = N3.frac (5710344571) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22841378284 : Int) * 274877906944 = (5710344571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P00AtanRatio) = q11EdgeS000G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P00AtanH0 : Rat := ((994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G025082P00AtanH1 : Rat := ((822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G025082P00AtanH2 : Rat := ((136005300166759833317828040700742017546793856236654788629640070995612798757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G025082P00AtanH3 : Rat := ((16071123660827676932475346705613676377506788818391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G025082P00AtanH4 : Rat := ((13293488458704116985515135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P00AtanP1 : Rat := ((521728561867104028089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082P00AtanP2 : Rat := ((272200692267916595376224495386169300991921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082P00AtanP3 : Rat := ((142014875716170268487781656221392261078989612425089162346068969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082P00AtanP4 : Rat := ((74093216871133029391163918060919778578770614577812919307493683638378877434507270241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082P00AtanP5 : Rat := ((38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082P00AtanP6 : Rat := ((20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082P00AtanH6_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 6 0 = q11EdgeS000G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P00AtanH5_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 5 1 = q11EdgeS000G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-521728561867104028089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH6)) = q11EdgeS000G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 5 0 q11EdgeS000G025082P00AtanH6 q11EdgeS000G025082P00AtanH5 q11EdgeS000G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d15c2020a80f80b : q11EdgeS000G025082P00AtanH4 = N3.frac (13293488458704116985515135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanH4_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 4 2 = q11EdgeS000G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH4 = N3.frac (13293488458704116985515135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d15c2020a80f80b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-521728561867104028089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-521728561867104028089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH5) = N3.frac (-521728561867104028089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-521728561867104028089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293488458704116985515135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH5)) = N3.frac (13293488458704116985515135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293488458704116985515135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293488458704116985515135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH5)) = q11EdgeS000G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 4 1 q11EdgeS000G025082P00AtanH5 q11EdgeS000G025082P00AtanH4 q11EdgeS000G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_467d228831f43d60 : q11EdgeS000G025082P00AtanH3 = N3.frac (16071123660827676932475346705613676377506788818391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanH3_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 3 3 = q11EdgeS000G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH3 = N3.frac (16071123660827676932475346705613676377506788818391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467d228831f43d60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH4 = N3.frac (13293488458704116985515135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d15c2020a80f80b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-521728561867104028089 : Int) * (13293488458704116985515135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-770621401750738252169493466490976958352736335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH4) = N3.frac (-770621401750738252169493466490976958352736335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-770621401750738252169493466490976958352736335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071123660827676932475346705613676377506788818391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH4)) = N3.frac (16071123660827676932475346705613676377506788818391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071123660827676932475346705613676377506788818391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071123660827676932475346705613676377506788818391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH4)) = q11EdgeS000G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 3 2 q11EdgeS000G025082P00AtanH4 q11EdgeS000G025082P00AtanH3 q11EdgeS000G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6eb0e1d591a54a46 : q11EdgeS000G025082P00AtanH2 = N3.frac (136005300166759833317828040700742017546793856236654788629640070995612798757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanH2_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 2 4 = q11EdgeS000G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH2 = N3.frac (136005300166759833317828040700742017546793856236654788629640070995612798757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb0e1d591a54a46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH3 = N3.frac (16071123660827676932475346705613676377506788818391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467d228831f43d60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-521728561867104028089 : Int) * (16071123660827676932475346705613676377506788818391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-8384764235152012017173371292541634384480764553574229144721300783784799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH3) = N3.frac (-8384764235152012017173371292541634384480764553574229144721300783784799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-8384764235152012017173371292541634384480764553574229144721300783784799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136005300166759833317828040700742017546793856236654788629640070995612798757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH3)) = N3.frac (136005300166759833317828040700742017546793856236654788629640070995612798757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136005300166759833317828040700742017546793856236654788629640070995612798757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136005300166759833317828040700742017546793856236654788629640070995612798757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH3)) = q11EdgeS000G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 2 3 q11EdgeS000G025082P00AtanH3 q11EdgeS000G025082P00AtanH2 q11EdgeS000G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b8b61470c955e5a : q11EdgeS000G025082P00AtanH1 = N3.frac (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanH1_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 1 5 = q11EdgeS000G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH1 = N3.frac (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b8b61470c955e5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH2 = N3.frac (136005300166759833317828040700742017546793856236654788629640070995612798757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb0e1d591a54a46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-521728561867104028089 : Int) * (136005300166759833317828040700742017546793856236654788629640070995612798757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-70957849662307411485561274213586487915173550404028449115622217859790684747211993126157632285373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH2) = N3.frac (-70957849662307411485561274213586487915173550404028449115622217859790684747211993126157632285373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-70957849662307411485561274213586487915173550404028449115622217859790684747211993126157632285373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH2)) = N3.frac (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH2)) = q11EdgeS000G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 1 4 q11EdgeS000G025082P00AtanH2 q11EdgeS000G025082P00AtanH1 q11EdgeS000G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da898fd7365ef9d5 : q11EdgeS000G025082P00AtanH0 = N3.frac (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanH0_exact : hsum (-q11EdgeS000G025082P00AtanDown ^ 2) 0 6 = q11EdgeS000G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge8 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (-521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P00AtanH0 = N3.frac (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da898fd7365ef9d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P00AtanH1 = N3.frac (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b8b61470c955e5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-521728561867104028089 : Int) * (822142135280563459487626673052636804658295720456099231082264152357975222371304975779461930573725641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-142978344630092820717043132436091909869529975395986991314330036130446015692454491835924192432790601868412855699681176683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH1) = N3.frac (-142978344630092820717043132436091909869529975395986991314330036130446015692454491835924192432790601868412855699681176683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-142978344630092820717043132436091909869529975395986991314330036130446015692454491835924192432790601868412855699681176683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH1)) = N3.frac (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P00AtanDown ^ 2)) * q11EdgeS000G025082P00AtanH1)) = q11EdgeS000G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P00AtanDown ^ 2) 0 5 q11EdgeS000G025082P00AtanH1 q11EdgeS000G025082P00AtanH0 q11EdgeS000G025082P00AtanH1_exact hBridge33
theorem q11EdgeS000G025082P00AtanP0_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11cb7f2cc210f82f : q11EdgeS000G025082P00AtanP1 = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP1_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP1 = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11cb7f2cc210f82f
  have hBridge2 : q11EdgeS000G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP0 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521728561867104028089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (521728561867104028089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP0 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 0 q11EdgeS000G025082P00AtanP0 q11EdgeS000G025082P00AtanP1 q11EdgeS000G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7110134de4033e41 : q11EdgeS000G025082P00AtanP2 = N3.frac (272200692267916595376224495386169300991921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP2_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP2 = N3.frac (272200692267916595376224495386169300991921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7110134de4033e41
  have hBridge2 : q11EdgeS000G025082P00AtanP1 = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11cb7f2cc210f82f
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521728561867104028089 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (272200692267916595376224495386169300991921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP1 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (272200692267916595376224495386169300991921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272200692267916595376224495386169300991921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (272200692267916595376224495386169300991921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP1 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 1 q11EdgeS000G025082P00AtanP1 q11EdgeS000G025082P00AtanP2 q11EdgeS000G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21e8b3eaee2ce3dd : q11EdgeS000G025082P00AtanP3 = N3.frac (142014875716170268487781656221392261078989612425089162346068969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP3_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP3 = N3.frac (142014875716170268487781656221392261078989612425089162346068969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21e8b3eaee2ce3dd
  have hBridge2 : q11EdgeS000G025082P00AtanP2 = N3.frac (272200692267916595376224495386169300991921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7110134de4033e41
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272200692267916595376224495386169300991921 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (142014875716170268487781656221392261078989612425089162346068969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP2 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (142014875716170268487781656221392261078989612425089162346068969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142014875716170268487781656221392261078989612425089162346068969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (142014875716170268487781656221392261078989612425089162346068969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP2 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 2 q11EdgeS000G025082P00AtanP2 q11EdgeS000G025082P00AtanP3 q11EdgeS000G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6f8ca34b0e95172 : q11EdgeS000G025082P00AtanP4 = N3.frac (74093216871133029391163918060919778578770614577812919307493683638378877434507270241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP4_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP4 = N3.frac (74093216871133029391163918060919778578770614577812919307493683638378877434507270241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6f8ca34b0e95172
  have hBridge2 : q11EdgeS000G025082P00AtanP3 = N3.frac (142014875716170268487781656221392261078989612425089162346068969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21e8b3eaee2ce3dd
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142014875716170268487781656221392261078989612425089162346068969 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74093216871133029391163918060919778578770614577812919307493683638378877434507270241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP3 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (74093216871133029391163918060919778578770614577812919307493683638378877434507270241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74093216871133029391163918060919778578770614577812919307493683638378877434507270241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74093216871133029391163918060919778578770614577812919307493683638378877434507270241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP3 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 3 q11EdgeS000G025082P00AtanP3 q11EdgeS000G025082P00AtanP4 q11EdgeS000G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e337e037cba1f5b : q11EdgeS000G025082P00AtanP5 = N3.frac (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP5_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP5 = N3.frac (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e337e037cba1f5b
  have hBridge2 : q11EdgeS000G025082P00AtanP4 = N3.frac (74093216871133029391163918060919778578770614577812919307493683638378877434507270241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6f8ca34b0e95172
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74093216871133029391163918060919778578770614577812919307493683638378877434507270241 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP4 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP4 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 4 q11EdgeS000G025082P00AtanP4 q11EdgeS000G025082P00AtanP5 q11EdgeS000G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f089e62aea643d74 : q11EdgeS000G025082P00AtanP6 = N3.frac (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanP6_exact : (q11EdgeS000G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P00AtanP6 = N3.frac (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f089e62aea643d74
  have hBridge2 : q11EdgeS000G025082P00AtanP5 = N3.frac (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e337e037cba1f5b
  have hBridge3 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22841378283 : Int) * (22841378283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521728561867104028089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P00AtanDown ^ 2) = (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanDown) := pow_two q11EdgeS000G025082P00AtanDown
  have hBridge10 : (q11EdgeS000G025082P00AtanDown ^ 2) = N3.frac (521728561867104028089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38656547482283684666853960095497046989039695990709932399475482540632749582463807704270333513926777799449 : Int) * (521728561867104028089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P00AtanP5 * (q11EdgeS000G025082P00AtanDown ^ 2)) = N3.frac (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P00AtanP5 * (q11EdgeS000G025082P00AtanDown ^ 2)) = q11EdgeS000G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P00AtanDown ^ 2) 5 q11EdgeS000G025082P00AtanP5 q11EdgeS000G025082P00AtanP6 q11EdgeS000G025082P00AtanP5_exact hBridge19
def q11EdgeS000G025082P00AtanSeries : QI := ⟨((356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Rat) / (5005 * 2 ^ 520)), ((356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G025082P00AtanShifted : QI := ⟨((356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Rat) / (5005 * 2 ^ 520)), ((356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G025082P00AtanPositive : QI := ⟨((507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G025082P00AtanValue : QI := ⟨((1704270732881 : Rat) / 1099511627776), ((1704270732883 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a7702555bfcb2100 : q11EdgeS000G025082P00AtanSeries.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30ce6eb3f1d5906f : q11EdgeS000G025082P00AtanSeries.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanSeries_exact : atser q11EdgeS000G025082P00AtanRatio = q11EdgeS000G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P00AtanRatio q11EdgeS000G025082P00AtanDown q11EdgeS000G025082P00AtanUp q11EdgeS000G025082P00AtanH0 q11EdgeS000G025082P00AtanP6 q11EdgeS000G025082P00AtanSeries
    q11EdgeS000G025082P00AtanDown_exact q11EdgeS000G025082P00AtanUp_exact q11EdgeS000G025082P00AtanH0_exact q11EdgeS000G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00AtanDown = N3.frac (22841378283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P00AtanUp = N3.frac (5710344571) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G025082P00AtanH0 = N3.frac (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da898fd7365ef9d5
  have hBridge7 : q11EdgeS000G025082P00AtanP6 = N3.frac (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f089e62aea643d74
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22841378283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22841378283 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22841378283 : Int) * (994023224718829714196811838088723479707067200263855065448489522232018888460791405440577536820420274500954308353808103773077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (22704860497890305815030154706357080716573195949728430961794672228263481926134120105223455796507580528918996401607957901871771347886791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) = N3.frac (22704860497890305815030154706357080716573195949728430961794672228263481926134120105223455796507580528918996401607957901871771347886791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22841378283 : Int) * (20168224924679287828917355337009251727247819915911391826650186567071028450911842005915675196640609117182636172591687304722961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) = N3.frac (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat)) = N3.frac (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((22704860497890305815030154706357080716573195949728430961794672228263481926134120105223455796507580528918996401607957901871771347886791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) - ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat))) = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((22704860497890305815030154706357080716573195949728430961794672228263481926134120105223455796507580528918996401607957901871771347886791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (460670054801228795755339099596557268572838593186393351421551272090994512177132879541449460965828563645107268017326006228425844716855963 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (356830397126422120190205932360679520968324051581329397313314922194117586657511641195595421345709773430607710400779778266344697144038291026986145965893164321563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) + ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat))) = N3.frac (356830397126422120190205932360679520968324051581329397313314922194117586657511641195595421345709773430607710400779778266344697144038291026986145965893164321563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5710344571 : Int) * 1099511627776 - (22841378283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082P00AtanUp - q11EdgeS000G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((356830397126422120190205932360679520968324051581329397313314922194117586657511641195595421345709773430607710400779778266344697144038291026986145965893164321563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) + ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P00AtanUp - q11EdgeS000G025082P00AtanDown)) = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P00AtanSeries.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7702555bfcb2100
  have hBridge52 : q11EdgeS000G025082P00AtanSeries.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ce6eb3f1d5906f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) - ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat))) = q11EdgeS000G025082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanH0) + ((q11EdgeS000G025082P00AtanDown * q11EdgeS000G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P00AtanUp - q11EdgeS000G025082P00AtanDown)) = q11EdgeS000G025082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5746b708d6fb640b : q11EdgeS000G025082P00AtanShifted.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a4d88da5133ad9f : q11EdgeS000G025082P00AtanShifted.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanShifted_exact : atanS q11EdgeS000G025082P00AtanReduced = q11EdgeS000G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P00AtanReduced q11EdgeS000G025082P00AtanRatio q11EdgeS000G025082P00AtanIndex q11EdgeS000G025082P00AtanSeries q11EdgeS000G025082P00AtanShifted
    q11EdgeS000G025082P00AtanIndex_exact q11EdgeS000G025082P00AtanRatio_exact q11EdgeS000G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00AtanSeries.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7702555bfcb2100
  have hBridge5 : q11EdgeS000G025082P00AtanSeries.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ce6eb3f1d5906f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P00AtanSeries.lo) = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P00AtanSeries.hi) = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P00AtanShifted.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5746b708d6fb640b
  have hBridge17 : q11EdgeS000G025082P00AtanShifted.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a4d88da5133ad9f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P00AtanSeries.lo) = q11EdgeS000G025082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P00AtanSeries.hi) = q11EdgeS000G025082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_949e61266466daa2 : q11EdgeS000G025082P00AtanPositive.lo = N3.frac (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_644d32d8c0c40bfb : q11EdgeS000G025082P00AtanPositive.hi = N3.frac (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P00AtanPositive_exact : atanP q11EdgeS000G025082P00AtanMagnitude = q11EdgeS000G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P00AtanMagnitude q11EdgeS000G025082P00AtanReduced q11EdgeS000G025082P00AtanShifted q11EdgeS000G025082P00AtanPositive
    q11EdgeS000G025082P00AtanReduced_exact q11EdgeS000G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00AtanMagnitude = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (10781234371574216556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10557263795524216556998 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P00AtanShifted.lo = N3.frac (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5746b708d6fb640b
  have hBridge24 : q11EdgeS000G025082P00AtanShifted.hi = N3.frac (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a4d88da5133ad9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (356830397142046471684537473478744415103438848941601131017353102804167667240436626748388348274411905476440487716434712056607337291630008145260983833851146652443 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P00AtanShifted.hi) = N3.frac (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (356830397126422120189851216418482574795592440474640048216513836477364063776917046716085355571333381113360794315836090272337964547664950002190258065461185230053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P00AtanShifted.lo) = N3.frac (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P00AtanPositive.lo = N3.frac (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949e61266466daa2
  have hBridge46 : q11EdgeS000G025082P00AtanPositive.hi = N3.frac (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_644d32d8c0c40bfb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P00AtanShifted.hi) = q11EdgeS000G025082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P00AtanShifted.lo) = q11EdgeS000G025082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P00AtanValue_exact : atanI q11EdgeS000G025082P00AtanArgument = q11EdgeS000G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P00AtanArgument q11EdgeS000G025082P00AtanMagnitude q11EdgeS000G025082P00AtanPositive q11EdgeS000G025082P00AtanValue
    q11EdgeS000G025082P00AtanMagnitude_exact q11EdgeS000G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00AtanArgument = N3.frac (10781234371574216556999) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (10781234371574216556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781234371574216556999 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P00AtanPositive.lo = N3.frac (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949e61266466daa2
  have hBridge10 : q11EdgeS000G025082P00AtanPositive.hi = N3.frac (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_644d32d8c0c40bfb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1704270732881 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71429362874327638536994957507460146534334681330573848046259733720118495278480751698365111030121120061177608285690614489077733212553467405801101791461799928901416527748661248 rfl
  have hInt13 : (507891177597773916548140882403092237658609644111083196098499752647597319381501616499417031113696339173713200898758222060168666972423914471581021613137607822057938961305718673 : Int) * 1099511627776 < ((1704270732881 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256237036976076162651325331144982528602551187478336937381017732226304497741627171245450225211701886069626148795478148618944914167689660438837083820234737671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P00AtanPositive.lo) = N3.frac (1704270732881) 1099511627776 := root129_rdn_cert (1704270732881 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1704270732883 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71429364683131654348192889785164201967959635992546479344957993774508176571195453587878853314855056390893759128591019886234948388213516156088277544124604607319828135344603135 rfl
  have hInt17 : (507891177598071927404398932134969490129895606067402375927752435820201817527531428436088518955976568660469777835563471692115665432053945339715715038187130525764581732625920111 : Int) * 1099511627776 ≤ (1704270732883 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256237035167272146840127398867278473168926232816364306082319472171914816448912469355936482926967949739909997952577743221787698992029611688549908067571932992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G025082P00AtanPositive.hi) = N3.frac (1704270732883) 1099511627776 := root129_rup_cert (1704270732883 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P00AtanValue.lo = N3.frac (1704270732881) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082P00AtanValue.hi = N3.frac (1704270732883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704270732881 : Int) * 1099511627776 = (1704270732881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P00AtanPositive.lo) = q11EdgeS000G025082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704270732883 : Int) * 1099511627776 = (1704270732883 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P00AtanPositive.hi) = q11EdgeS000G025082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P00 : EV := ⟨⟨((-473027897385 : Rat) / 1099511627776), ((-473027897381 : Rat) / 1099511627776)⟩, ⟨((844647402907 : Rat) / 1099511627776), ((211161850727 : Rat) / 274877906944)⟩, ⟨((1704270732881 : Rat) / 1099511627776), ((1704270732883 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082P00AtU_exact : edge q11EdgeS000G025082P00U q11EdgeS000G025082Y = q11EdgeS000G025082P00 := by
  refine q11Edge082_exact q11EdgeS000G025082P00U q11EdgeS000G025082Y q11EdgeS000G025082P00LogArgument q11EdgeS000G025082P00AtanArgument q11EdgeS000G025082P00LogValue q11EdgeS000G025082P00AtanValue q11EdgeS000G025082P00
    q11EdgeS000G025082P00LogArgument_exact q11EdgeS000G025082P00AtanArgument_exact q11EdgeS000G025082P00LogValue_exact q11EdgeS000G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P00U = N3.frac (10781234371574216556999) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (10781234371574216556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781234371574216556999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P00LogValue.lo = N3.frac (844647402907) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G025082P00LogValue.hi = N3.frac (211161850727) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844647402907 : Int) * (1099511627776 : Int) = (844647402907 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) = N3.frac (844647402907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (211161850727 : Int) * (274877906944 : Int) = (211161850727 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) = N3.frac (211161850727) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P00AtanValue.lo = N3.frac (1704270732881) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082P00AtanValue.hi = N3.frac (1704270732883) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844647402907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254864224869 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254864224869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781234371574216556999 : Int) * (-254864224869 : Int) * (5499661630525938855127684218880000 : Int) = (-2747750941242283030105496091808131 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2747750941242283030105496091808131) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1704270732881 : Int) * (8593221297696779461137006592 : Int) = (596416402794551947031328125 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.lo) = N3.frac (596416402794551947031328125) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2747750941242283030105496091808131 : Int) * 8593221297696779461137006592 + (596416402794551947031328125 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-2366044443453769784005446091808131 : Int) * 5499661630525938855127684218880000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.lo)) = N3.frac (-2366044443453769784005446091808131) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((211161850727 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63716056217 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-63716056217) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781234371574216556999 : Int) * (-63716056217 : Int) * (1374915407631484713781921054720000 : Int) = (-686937735307875448933480468812783 : Int) * 5001913114507205005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (-686937735307875448933480468812783) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1704270732883 : Int) * (8593221297696779461137006592 : Int) = (596416402795251855081484375 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.hi) = N3.frac (596416402795251855081484375) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-686937735307875448933480468812783 : Int) * 8593221297696779461137006592 + (596416402795251855081484375 : Int) * 1374915407631484713781921054720000) * (1374915407631484713781921054720000 : Int) = (-591511110860635152120442968812783 : Int) * 1374915407631484713781921054720000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.hi)) = N3.frac (-591511110860635152120442968812783) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-473027897385 : Int) * 5499661630525938855127684218880000 ≤ (-2366044443453769784005446091808131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4431185728730630108076864746553344 rfl
  have hInt80 : (-2366044443453769784005446091808131 : Int) * 1099511627776 < ((-473027897385 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068475901795308747050819472326655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.lo))) = N3.frac (-473027897385) 1099511627776 := root129_rdn_cert (-473027897385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374915407631484713781921054720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-473027897381 : Int)-1) * 1374915407631484713781921054720000 < (-591511110860635152120442968812783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69702473942567153400328216379391 rfl
  have hInt84 : (-591511110860635152120442968812783 : Int) * 1099511627776 ≤ (-473027897381 : Int) * 1374915407631484713781921054720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305212933688917560381592838340608 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.hi))) = N3.frac (-473027897381) 1099511627776 := root129_rup_cert (-473027897381 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P00.g.lo = N3.frac (-473027897385) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-473027897385 : Int) * 1099511627776 = (-473027897385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.lo))) = q11EdgeS000G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P00.g.hi = N3.frac (-473027897381) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-473027897381 : Int) * 1099511627776 = (-473027897381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P00AtanValue.hi))) = q11EdgeS000G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P00.l.lo = N3.frac (844647402907) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844647402907 : Int) * 1099511627776 = (844647402907 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.lo) = q11EdgeS000G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P00.l.hi = N3.frac (211161850727) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (211161850727 : Int) * 274877906944 = (211161850727 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P00LogValue.hi) = q11EdgeS000G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P00.a.lo = N3.frac (1704270732881) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704270732881 : Int) * 1099511627776 = (1704270732881 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082P00AtanValue.lo = q11EdgeS000G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P00.a.hi = N3.frac (1704270732883) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704270732883 : Int) * 1099511627776 = (1704270732883 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082P00AtanValue.hi = q11EdgeS000G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P00_exact : edge (q11EdgeS000G025082X - pinnedEdge 0) q11EdgeS000G025082Y = q11EdgeS000G025082P00 := by
  rw [q11EdgeS000G025082P00U_exact]
  exact q11EdgeS000G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
