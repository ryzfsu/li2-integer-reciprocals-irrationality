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
def q11EdgeS000G025082P02U : Rat := ((9530756092947415305749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082P02LogArgument : Rat := ((90885474522190449692342744507383471152451001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082P02AtanArgument : Rat := ((9530756092947415305749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082P02U_exact : q11EdgeS000G025082X - pinnedEdge 2 = q11EdgeS000G025082P02U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (16 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (9530756092947415305749 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 2) = N3.frac (9530756092947415305749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P02U = N3.frac (9530756092947415305749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9530756092947415305749 : Int) * 5001913114507205005000 = (9530756092947415305749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 2) = q11EdgeS000G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P02LogArgument_exact : q11EdgeS000G025082P02U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P02LogArgument := by
  have hBridge1 : q11EdgeS000G025082P02U = N3.frac (9530756092947415305749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9530756092947415305749 : Int) * (9530756092947415305749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (90835311703254280858740244507383471152451001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082P02U * q11EdgeS000G025082P02U) = N3.frac (90835311703254280858740244507383471152451001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02U ^ 2) = (q11EdgeS000G025082P02U * q11EdgeS000G025082P02U) := pow_two q11EdgeS000G025082P02U
  have hBridge8 : (q11EdgeS000G025082P02U ^ 2) = N3.frac (90835311703254280858740244507383471152451001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90835311703254280858740244507383471152451001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P02U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P02LogArgument = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 = (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P02U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P02AtanArgument_exact : q11EdgeS000G025082P02U / q11EdgeS000G025082Y = q11EdgeS000G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P02U = N3.frac (9530756092947415305749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9530756092947415305749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (9530756092947415305749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P02U / q11EdgeS000G025082Y) = N3.frac (9530756092947415305749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P02AtanArgument = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9530756092947415305749 : Int) * 223970576050000000000 = (9530756092947415305749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P02U / q11EdgeS000G025082Y) = q11EdgeS000G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P02LogK : Int := 2
def q11EdgeS000G025082P02LogDown : Rat := ((998532091653 : Rat) / 1099511627776)
def q11EdgeS000G025082P02LogUp : Rat := ((499266045827 : Rat) / 549755813888)
def q11EdgeS000G025082P02LogY : Rat := ((-100979536123 : Rat) / 2098043719429)
theorem q11EdgeS000G025082P02LogK_exact : logRed q11EdgeS000G025082P02LogArgument = q11EdgeS000G025082P02LogK := by
  have hBridge1 : q11EdgeS000G025082P02LogArgument = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11497431066233654194071582331561407523549001 : Int) * 90885474522190449692342744507383471152451001 + (-41766011749882061307166884638640523906995891 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P02LogArgument.num = (90885474522190449692342744507383471152451001 : Int) ∧ q11EdgeS000G025082P02LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (11497431066233654194071582331561407523549001) (-41766011749882061307166884638640523906995891) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90885474522190449692342744507383471152451001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90885474522190449692342744507383471152451001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90885474522190449692342744507383471152451001 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90885474522190449692342744507383471152451001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P02LogArgument / pow2z (2 : Int)) = N3.frac (90885474522190449692342744507383471152451001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (90885474522190449692342744507383471152451001 : Int) * 3 ≤ (4 : Int) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127649733314695334574957815391402386942646997 rfl
  have hBridge42 : (q11EdgeS000G025082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100076539220316670912996512228388200100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100076539220316670912996512228388200099999999 rfl
  have hInt45 : (2 : Int) * 100076539220316670912996512228388200100000000 ≤ (90885474522190449692342744507383471152451001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72503345125938007251035209065374013257353003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90885474522190449692342744507383471152451001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G025082P02LogDown_exact : rdn (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK) = q11EdgeS000G025082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogArgument = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90885474522190449692342744507383471152451001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK) = N3.frac (90885474522190449692342744507383471152451001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998532091653 : Int) * 100076539220316670912996512228388200100000000 ≤ (90885474522190449692342744507383471152451001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31501974529136878910222126751634996290603776 rfl
  have hInt18 : (90885474522190449692342744507383471152451001 : Int) * 1099511627776 < ((998532091653 : Int)+1) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68574564691179792002774385476753203809396223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK)) = N3.frac (998532091653) 1099511627776 := root129_rdn_cert (998532091653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P02LogDown = N3.frac (998532091653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998532091653 : Int) * 1099511627776 = (998532091653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK)) = q11EdgeS000G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P02LogUp_exact : rup (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK) = q11EdgeS000G025082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogArgument = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90885474522190449692342744507383471152451001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (90885474522190449692342744507383471152451001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK) = N3.frac (90885474522190449692342744507383471152451001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998532091654 : Int)-1) * 100076539220316670912996512228388200100000000 < (90885474522190449692342744507383471152451001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31501974529136878910222126751634996290603775 rfl
  have hInt18 : (90885474522190449692342744507383471152451001 : Int) * 1099511627776 ≤ (998532091654 : Int) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68574564691179792002774385476753203809396224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK)) = N3.frac (998532091654) 1099511627776 := root129_rup_cert (998532091654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P02LogUp = N3.frac (499266045827) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998532091654 : Int) * 549755813888 = (499266045827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P02LogArgument / pow2z q11EdgeS000G025082P02LogK)) = q11EdgeS000G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P02LogY_exact : logCoordinate q11EdgeS000G025082P02LogDown = q11EdgeS000G025082P02LogY := by
  have hBridge1 : q11EdgeS000G025082P02LogDown = N3.frac (998532091653) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998532091653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100979536123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P02LogDown - (1 : Rat)) = N3.frac (-100979536123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998532091653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098043719429 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P02LogDown + (1 : Rat)) = N3.frac (2098043719429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100979536123 : Int) * 1099511627776 * (2098043719429 : Int) = (-100979536123 : Int) * 1099511627776 * (2098043719429 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P02LogDown - (1 : Rat)) / (q11EdgeS000G025082P02LogDown + (1 : Rat))) = N3.frac (-100979536123) (2098043719429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P02LogDown = ((q11EdgeS000G025082P02LogDown - (1 : Rat)) / (q11EdgeS000G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P02LogDown = N3.frac (-100979536123) (2098043719429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt23 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100979536123 : Int) * 2098043719429 = (-100979536123 : Int) * 2098043719429 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P02LogDown = q11EdgeS000G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P02LogH0 : Rat := ((818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044 : Rat) / 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495)
def q11EdgeS000G025082P02LogH1 : Rat := ((62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981 : Rat) / 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695)
def q11EdgeS000G025082P02LogH2 : Rat := ((8457494228749476895786480939304624809517159320945664922658853313463308563104 : Rat) / 42217489312068378037167026329580123775863276508845367927869694585846694625895)
def q11EdgeS000G025082P02LogH3 : Rat := ((274522884845914128821900624190101365058719307569865 : Rat) / 1918197541553513438469196099678182135635476598314419)
def q11EdgeS000G025082P02LogH4 : Rat := ((48511433735430743549786612 : Rat) / 435776957414911774736518059)
def q11EdgeS000G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P02LogP1 : Rat := ((10196866715616261871129 : Rat) / 4401787448635472472086041)
def q11EdgeS000G025082P02LogP2 : Rat := ((103976090816042771548257617836277416203734641 : Rat) / 19375732742964782206759556562405880157934107053681)
def q11EdgeS000G025082P02LogP3 : Rat := ((1060230339662000225495750470485551828681575944391013328740455079689 : Rat) / 85287857196097733408418235009252775304774295977465389753272110274437766921)
def q11EdgeS000G025082P02LogP4 : Rat := ((10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881 : Rat) / 375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761)
def q11EdgeS000G025082P02LogP5 : Rat := ((110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649 : Rat) / 1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201)
def q11EdgeS000G025082P02LogP6 : Rat := ((1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721 : Rat) / 7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241)
theorem q11EdgeS000G025082P02LogH6_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 6 0 = q11EdgeS000G025082P02LogH6 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P02LogH5_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 5 1 = q11EdgeS000G025082P02LogH5 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4401787448635472472086041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH6)) = q11EdgeS000G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 5 0 q11EdgeS000G025082P02LogH6 q11EdgeS000G025082P02LogH5 q11EdgeS000G025082P02LogH6_exact hBridge32
theorem q11EdgeS000G025082P02LogH4_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 4 2 = q11EdgeS000G025082P02LogH4 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH4 = N3.frac (48511433735430743549786612) (435776957414911774736518059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48419661934990197192946451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (1 : Int) * (48419661934990197192946451 : Int) = (10196866715616261871129 : Int) * 4401787448635472472086041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH5) = N3.frac (10196866715616261871129) (48419661934990197192946451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48419661934990197192946451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435776957414911774736518059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48419661934990197192946451 + (10196866715616261871129 : Int) * 9) * (435776957414911774736518059 : Int) = (48511433735430743549786612 : Int) * 9 * 48419661934990197192946451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH5)) = N3.frac (48511433735430743549786612) (435776957414911774736518059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435776957414911774736518059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435776957414911774736518059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48511433735430743549786612 : Int) * 435776957414911774736518059 = (48511433735430743549786612 : Int) * 435776957414911774736518059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH5)) = q11EdgeS000G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 4 1 q11EdgeS000G025082P02LogH5 q11EdgeS000G025082P02LogH4 q11EdgeS000G025082P02LogH5_exact hBridge32
theorem q11EdgeS000G025082P02LogH3_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 3 3 = q11EdgeS000G025082P02LogH3 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH3 = N3.frac (274522884845914128821900624190101365058719307569865) (1918197541553513438469196099678182135635476598314419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH4 = N3.frac (48511433735430743549786612) (435776957414911774736518059) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435776957414911774736518059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (48511433735430743549786612 : Int) * (1918197541553513438469196099678182135635476598314419 : Int) = (494664623983637612015467093218202825079793524948 : Int) * 4401787448635472472086041 * 435776957414911774736518059 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH4) = N3.frac (494664623983637612015467093218202825079793524948) (1918197541553513438469196099678182135635476598314419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1918197541553513438469196099678182135635476598314419 + (494664623983637612015467093218202825079793524948 : Int) * 7) * (1918197541553513438469196099678182135635476598314419 : Int) = (274522884845914128821900624190101365058719307569865 : Int) * 7 * 1918197541553513438469196099678182135635476598314419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH4)) = N3.frac (274522884845914128821900624190101365058719307569865) (1918197541553513438469196099678182135635476598314419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274522884845914128821900624190101365058719307569865 : Int) * 1918197541553513438469196099678182135635476598314419 = (274522884845914128821900624190101365058719307569865 : Int) * 1918197541553513438469196099678182135635476598314419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH4)) = q11EdgeS000G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 3 2 q11EdgeS000G025082P02LogH4 q11EdgeS000G025082P02LogH3 q11EdgeS000G025082P02LogH4_exact hBridge32
theorem q11EdgeS000G025082P02LogH2_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 2 4 = q11EdgeS000G025082P02LogH2 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH2 = N3.frac (8457494228749476895786480939304624809517159320945664922658853313463308563104) (42217489312068378037167026329580123775863276508845367927869694585846694625895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH3 = N3.frac (274522884845914128821900624190101365058719307569865) (1918197541553513438469196099678182135635476598314419) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1918197541553513438469196099678182135635476598314419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8443497862413675607433405265916024755172655301769073585573938917169338925179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (274522884845914128821900624190101365058719307569865 : Int) * (8443497862413675607433405265916024755172655301769073585573938917169338925179 : Int) = (2799273267160257670615134677720010868900803835318267416982879258793927585 : Int) * 4401787448635472472086041 * 1918197541553513438469196099678182135635476598314419 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH3) = N3.frac (2799273267160257670615134677720010868900803835318267416982879258793927585) (8443497862413675607433405265916024755172655301769073585573938917169338925179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8443497862413675607433405265916024755172655301769073585573938917169338925179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42217489312068378037167026329580123775863276508845367927869694585846694625895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8443497862413675607433405265916024755172655301769073585573938917169338925179 + (2799273267160257670615134677720010868900803835318267416982879258793927585 : Int) * 5) * (42217489312068378037167026329580123775863276508845367927869694585846694625895 : Int) = (8457494228749476895786480939304624809517159320945664922658853313463308563104 : Int) * 5 * 8443497862413675607433405265916024755172655301769073585573938917169338925179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH3)) = N3.frac (8457494228749476895786480939304624809517159320945664922658853313463308563104) (42217489312068378037167026329580123775863276508845367927869694585846694625895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42217489312068378037167026329580123775863276508845367927869694585846694625895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42217489312068378037167026329580123775863276508845367927869694585846694625895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8457494228749476895786480939304624809517159320945664922658853313463308563104 : Int) * 42217489312068378037167026329580123775863276508845367927869694585846694625895 = (8457494228749476895786480939304624809517159320945664922658853313463308563104 : Int) * 42217489312068378037167026329580123775863276508845367927869694585846694625895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH3)) = q11EdgeS000G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 2 3 q11EdgeS000G025082P02LogH3 q11EdgeS000G025082P02LogH2 q11EdgeS000G025082P02LogH3_exact hBridge32
theorem q11EdgeS000G025082P02LogH1_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 1 5 = q11EdgeS000G025082P02LogH1 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH1 = N3.frac (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981) (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH2 = N3.frac (8457494228749476895786480939304624809517159320945664922658853313463308563104) (42217489312068378037167026329580123775863276508845367927869694585846694625895) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42217489312068378037167026329580123775863276508845367927869694585846694625895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (8457494228749476895786480939304624809517159320945664922658853313463308563104 : Int) * (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) = (86239941398652168250778562614554595245446898666339212783561889159100278473582094785745559412224416 : Int) * 4401787448635472472086041 * 42217489312068378037167026329580123775863276508845367927869694585846694625895 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH2) = N3.frac (86239941398652168250778562614554595245446898666339212783561889159100278473582094785745559412224416) (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 + (86239941398652168250778562614554595245446898666339212783561889159100278473582094785745559412224416 : Int) * 3) * (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) = (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981 : Int) * 3 * 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH2)) = N3.frac (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981) (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981 : Int) * 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 = (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981 : Int) * 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH2)) = q11EdgeS000G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 1 4 q11EdgeS000G025082P02LogH2 q11EdgeS000G025082P02LogH1 q11EdgeS000G025082P02LogH2_exact hBridge32
theorem q11EdgeS000G025082P02LogH0_exact : hsum (q11EdgeS000G025082P02LogY ^ 2) 0 6 = q11EdgeS000G025082P02LogH0 := by
  have hBridge1 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt2 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge6 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge8 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P02LogH0 = N3.frac (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044) (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P02LogH1 = N3.frac (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981) (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695) := rfl
  have hInt19 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10196866715616261871129 : Int) * (62030378130320250054959712095694559048620310895708344281027941557340425502069754896374894330994434981 : Int) * (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) = (632515498114153446969326166841439381232282377709567583025437353473494654205650116175791970580077748787468842575677191563549 : Int) * 4401787448635472472086041 * 185832414566764793660126800599240013360124591991126015204733139004543975670788518404767446314746631695 := rfl
  have hBridge23 : ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH1) = N3.frac (632515498114153446969326166841439381232282377709567583025437353473494654205650116175791970580077748787468842575677191563549) (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 + (632515498114153446969326166841439381232282377709567583025437353473494654205650116175791970580077748787468842575677191563549 : Int) * 1) * (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) = (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044 : Int) * 1 * 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH1)) = N3.frac (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044) (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044 : Int) * 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 = (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044 : Int) * 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P02LogY ^ 2) * q11EdgeS000G025082P02LogH1)) = q11EdgeS000G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 0 5 q11EdgeS000G025082P02LogH1 q11EdgeS000G025082P02LogH0 q11EdgeS000G025082P02LogH1_exact hBridge32
theorem q11EdgeS000G025082P02LogP0_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P02LogP0 := by
  have hBridge1 : q11EdgeS000G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P02LogP1_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P02LogP1 := by
  have hBridge1 : q11EdgeS000G025082P02LogP1 = N3.frac (10196866715616261871129) (4401787448635472472086041) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10196866715616261871129 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 1 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP0 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10196866715616261871129 : Int) * 4401787448635472472086041 = (10196866715616261871129 : Int) * 4401787448635472472086041 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP0 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 0 q11EdgeS000G025082P02LogP0 q11EdgeS000G025082P02LogP1 q11EdgeS000G025082P02LogP0_exact hBridge19
theorem q11EdgeS000G025082P02LogP2_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P02LogP2 := by
  have hBridge1 : q11EdgeS000G025082P02LogP2 = N3.frac (103976090816042771548257617836277416203734641) (19375732742964782206759556562405880157934107053681) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP1 = N3.frac (10196866715616261871129) (4401787448635472472086041) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19375732742964782206759556562405880157934107053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10196866715616261871129 : Int) * (10196866715616261871129 : Int) * (19375732742964782206759556562405880157934107053681 : Int) = (103976090816042771548257617836277416203734641 : Int) * 4401787448635472472086041 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP1 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (103976090816042771548257617836277416203734641) (19375732742964782206759556562405880157934107053681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19375732742964782206759556562405880157934107053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19375732742964782206759556562405880157934107053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103976090816042771548257617836277416203734641 : Int) * 19375732742964782206759556562405880157934107053681 = (103976090816042771548257617836277416203734641 : Int) * 19375732742964782206759556562405880157934107053681 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP1 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 1 q11EdgeS000G025082P02LogP1 q11EdgeS000G025082P02LogP2 q11EdgeS000G025082P02LogP1_exact hBridge19
theorem q11EdgeS000G025082P02LogP3_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P02LogP3 := by
  have hBridge1 : q11EdgeS000G025082P02LogP3 = N3.frac (1060230339662000225495750470485551828681575944391013328740455079689) (85287857196097733408418235009252775304774295977465389753272110274437766921) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP2 = N3.frac (103976090816042771548257617836277416203734641) (19375732742964782206759556562405880157934107053681) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (19375732742964782206759556562405880157934107053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85287857196097733408418235009252775304774295977465389753272110274437766921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103976090816042771548257617836277416203734641 : Int) * (10196866715616261871129 : Int) * (85287857196097733408418235009252775304774295977465389753272110274437766921 : Int) = (1060230339662000225495750470485551828681575944391013328740455079689 : Int) * 19375732742964782206759556562405880157934107053681 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP2 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (1060230339662000225495750470485551828681575944391013328740455079689) (85287857196097733408418235009252775304774295977465389753272110274437766921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85287857196097733408418235009252775304774295977465389753272110274437766921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85287857196097733408418235009252775304774295977465389753272110274437766921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060230339662000225495750470485551828681575944391013328740455079689 : Int) * 85287857196097733408418235009252775304774295977465389753272110274437766921 = (1060230339662000225495750470485551828681575944391013328740455079689 : Int) * 85287857196097733408418235009252775304774295977465389753272110274437766921 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP2 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 2 q11EdgeS000G025082P02LogP2 q11EdgeS000G025082P02LogP3 q11EdgeS000G025082P02LogP2_exact hBridge19
theorem q11EdgeS000G025082P02LogP4_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P02LogP4 := by
  have hBridge1 : q11EdgeS000G025082P02LogP4 = N3.frac (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881) (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP3 = N3.frac (1060230339662000225495750470485551828681575944391013328740455079689) (85287857196097733408418235009252775304774295977465389753272110274437766921) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (85287857196097733408418235009252775304774295977465389753272110274437766921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1060230339662000225495750470485551828681575944391013328740455079689 : Int) * (10196866715616261871129 : Int) * (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 : Int) = (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881 : Int) * 85287857196097733408418235009252775304774295977465389753272110274437766921 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP3 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881) (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881 : Int) * 375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 = (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881 : Int) * 375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP3 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 3 q11EdgeS000G025082P02LogP3 q11EdgeS000G025082P02LogP4 q11EdgeS000G025082P02LogP3_exact hBridge19
theorem q11EdgeS000G025082P02LogP5_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P02LogP5 := by
  have hBridge1 : q11EdgeS000G025082P02LogP5 = N3.frac (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649) (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP4 = N3.frac (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881) (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10811027461385973982627951826822544446870052340208830397573820402415408291843115943398881 : Int) * (10196866715616261871129 : Int) * (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 : Int) = (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649 : Int) * 375419019326797562949751112321696996687120387860860636777238664655644395294522259403570598615649761 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP4 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649) (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649 : Int) * 1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 = (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649 : Int) * 1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP4 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 4 q11EdgeS000G025082P02LogP4 q11EdgeS000G025082P02LogP5 q11EdgeS000G025082P02LogP4_exact hBridge19
theorem q11EdgeS000G025082P02LogP6_exact : (q11EdgeS000G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P02LogP6 := by
  have hBridge1 : q11EdgeS000G025082P02LogP6 = N3.frac (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721) (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241) := rfl
  have hBridge2 : q11EdgeS000G025082P02LogP5 = N3.frac (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649) (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201) := rfl
  have hBridge3 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hInt4 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge8 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge10 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge9.trans hBridge8
  have hInt11 : (1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110238606082620009883495673333760661415351857649652185612791965120195037957327590230201613976542601461064806649 : Int) * (10196866715616261871129 : Int) * (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 : Int) = (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721 : Int) * 1652514727251735374908921551954834918322242091725839256170832752373759019170630109175628555025961537984149277384368313086201 * 4401787448635472472086041 := rfl
  have hBridge15 : (q11EdgeS000G025082P02LogP5 * (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721) (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721 : Int) * 7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 = (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721 : Int) * 7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 := rfl
  have hBridge19 : (q11EdgeS000G025082P02LogP5 * (q11EdgeS000G025082P02LogY ^ 2)) = q11EdgeS000G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02LogY ^ 2) 5 q11EdgeS000G025082P02LogP5 q11EdgeS000G025082P02LogP6 q11EdgeS000G025082P02LogP5_exact hBridge19
def q11EdgeS000G025082P02LogPositive : QI := ⟨((1418325214381 : Rat) / 1099511627776), ((1418325214383 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P02LogPositive_exact : logPos q11EdgeS000G025082P02LogArgument q11EdgeS000G025082P02LogK = q11EdgeS000G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P02LogArgument q11EdgeS000G025082P02LogK q11EdgeS000G025082P02LogDown q11EdgeS000G025082P02LogUp q11EdgeS000G025082P02LogY q11EdgeS000G025082P02LogH0 q11EdgeS000G025082P02LogP6 q11EdgeS000G025082P02LogPositive
    q11EdgeS000G025082P02LogDown_exact q11EdgeS000G025082P02LogUp_exact q11EdgeS000G025082P02LogY_exact q11EdgeS000G025082P02LogH0_exact q11EdgeS000G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02LogDown = N3.frac (998532091653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P02LogUp = N3.frac (499266045827) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P02LogY = N3.frac (-100979536123) (2098043719429) := rfl
  have hBridge7 : q11EdgeS000G025082P02LogH0 = N3.frac (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044) (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495) := rfl
  have hBridge8 : q11EdgeS000G025082P02LogP6 = N3.frac (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721) (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998532091653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998532091652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098043719429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098043719428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100979536123 : Int) * 1 < (0 : Int) * 2098043719429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100979536122 rfl
  have hBridge16 : q11EdgeS000G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P02LogY) = N3.frac (100979536123) (2098043719429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100979536123) (2098043719429))
  have hInt18 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100979536123 : Int) * (818627305487723164026885494384484723950742117781999999387587649778484209143667554158111926708431039050941361147837992169233044 : Int) * (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) = (-82664605565771697374876737923382788832925646955224989577344884958635119145408064681812122156531140596498956815182895273604859295803248412 : Int) * 2098043719429 * 817994789989609010579916168217643284569509835404290431804562212425010714489461904041936134737850961302153892305262314977669495 := rfl
  have hBridge22 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0) = N3.frac (-82664605565771697374876737923382788832925646955224989577344884958635119145408064681812122156531140596498956815182895273604859295803248412) (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82664605565771697374876737923382788832925646955224989577344884958635119145408064681812122156531140596498956815182895273604859295803248412 : Int) * (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) = (-165329211131543394749753475846765577665851293910449979154689769917270238290816129363624244313062281192997913630365790547209718591606496824 : Int) * 1 * 1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) = N3.frac (-165329211131543394749753475846765577665851293910449979154689769917270238290816129363624244313062281192997913630365790547209718591606496824) (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15261209007482987975329617389442792790740270867443579179630576369214817321431331296110361614026258891651707597444359608661512968232637693153668682285494377162389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100979536123 : Int) * (1124088373139800368429116227321036691106625241811233872043160975395341346758023592646505904108366670093941997267675915021243340336721 : Int) * (15261209007482987975329617389442792790740270867443579179630576369214817321431331296110361614026258891651707597444359608661512968232637693153668682285494377162389 : Int) = (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 2098043719429 * 7274018585101959928376915095242157923250304355725963120897262003313807934051782117511797706067581557269119571371480706757926117855834532585121820241 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) = N3.frac (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683) (15261209007482987975329617389442792790740270867443579179630576369214817321431331296110361614026258891651707597444359608661512968232637693153668682285494377162389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098043719429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100979536123 : Int) * (-100979536123 : Int) * (4401787448635472472086041 : Int) = (10196866715616261871129 : Int) * 2098043719429 * 2098043719429 := rfl
  have hBridge37 : (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) = N3.frac (10196866715616261871129) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P02LogY ^ 2) = (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogY) := pow_two q11EdgeS000G025082P02LogY
  have hBridge39 : (q11EdgeS000G025082P02LogY ^ 2) = N3.frac (10196866715616261871129) (4401787448635472472086041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4401787448635472472086041 - (10196866715616261871129 : Int) * 1) * (4401787448635472472086041 : Int) = (4391590581919856210214912 : Int) * 1 * 4401787448635472472086041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2)) = N3.frac (4391590581919856210214912) (4401787448635472472086041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15261209007482987975329617389442792790740270867443579179630576369214817321431331296110361614026258891651707597444359608661512968232637693153668682285494377162389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4401787448635472472086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15225855979654098475701312070454719039514954474830310282390127169691667691416047776100961602258965441325961454481388157595028474709476061888791380962240100302848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4391590581919856210214912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 4401787448635472472086041 * (15225855979654098475701312070454719039514954474830310282390127169691667691416047776100961602258965441325961454481388157595028474709476061888791380962240100302848 : Int) = (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 15261209007482987975329617389442792790740270867443579179630576369214817321431331296110361614026258891651707597444359608661512968232637693153668682285494377162389 * (4391590581919856210214912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))) = N3.frac (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683) (15225855979654098475701312070454719039514954474830310282390127169691667691416047776100961602258965441325961454481388157595028474709476061888791380962240100302848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15225855979654098475701312070454719039514954474830310282390127169691667691416047776100961602258965441325961454481388157595028474709476061888791380962240100302848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * (7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 : Int) = (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 1 * 15225855979654098475701312070454719039514954474830310282390127169691667691416047776100961602258965441325961454481388157595028474709476061888791380962240100302848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2)))) = N3.frac (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683) (7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G025082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G025082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499266045827 : Int) * 1099511627776 - (998532091653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998532091653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998532091653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998532091653 : Int) = (1 : Int) * 1099511627776 * (998532091653 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) / q11EdgeS000G025082P02LogDown) = N3.frac (1) (998532091653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-165329211131543394749753475846765577665851293910449979154689769917270238290816129363624244313062281192997913630365790547209718591606496824 : Int) * 7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 - (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355) * (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) = (-121009701086920923056648003779006264240042030837991419021754308607087568500539458337670835486995884197000855037478418047510923335260982540146905948651867221565943 : Int) * 1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 * 7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) = N3.frac (-121009701086920923056648003779006264240042030837991419021754308607087568500539458337670835486995884197000855037478418047510923335260982540146905948651867221565943) (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-121009701086920923056648003779006264240042030837991419021754308607087568500539458337670835486995884197000855037478418047510923335260982540146905948651867221565943 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) * (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Int) = (154529624715620781731374442112524150009513444826011723547029635336273984111094078575027232568623129372960189527058554028333829628640310126824132168560975019182456817514128770489 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogK : Rat) * L2.lo)) = N3.frac (154529624715620781731374442112524150009513444826011723547029635336273984111094078575027232568623129372960189527058554028333829628640310126824132168560975019182456817514128770489) (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-165329211131543394749753475846765577665851293910449979154689769917270238290816129363624244313062281192997913630365790547209718591606496824 : Int) * 7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 + (113509922480914774232796650841730104067409856450101100729183533530037785730867312313734080113643586269280439716558047361144720197905101202872683 : Int) * 1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355) * (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) = (-121009701086920885598373585077130767417147253067057076776501680073724327869973393425201544300782820664754417535094949184965816871105353362389240639968470273580553 : Int) * 1716188831663343024818539929814357954338958698159015085487800180567194677172647435980943976919876522720634097321082050385256642368072118355 * 7612927989827049237850656035227359519757477237415155141195063584845833845708023888050480801129482720662980727240694078797514237354738030944395690481120050151424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) = N3.frac (-121009701086920885598373585077130767417147253067057076776501680073724327869973393425201544300782820664754417535094949184965816871105353362389240639968470273580553) (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998532091653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-121009701086920885598373585077130767417147253067057076776501680073724327869973393425201544300782820664754417535094949184965816871105353362389240639968470273580553 : Int) * 998532091653 + (1 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) * (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) = (-121009701085662905881124815784565375146978028061809368802991245052968573888956818130238890692970313689167593261611288488666889320344853909881483798512825888628233 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 * 998532091653 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) / q11EdgeS000G025082P02LogDown)) = N3.frac (-121009701085662905881124815784565375146978028061809368802991245052968573888956818130238890692970313689167593261611288488666889320344853909881483798512825888628233) (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-121009701085662905881124815784565375146978028061809368802991245052968573888956818130238890692970313689167593261611288488666889320344853909881483798512825888628233 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960) * (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Int) = (154529624715740755598603470264139656691103975151692177692488145834556034797756467490130293287456024498434158074902473673325019361659715270206071279170611791638564965884754229831 : Int) * 1256133118321463124245358245812514320759983744173500598297185491499562584541823941528329332186364648909391819994714523001589849163531775105825288929384808274984960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) / q11EdgeS000G025082P02LogDown)) + ((q11EdgeS000G025082P02LogK : Rat) * L2.hi)) = N3.frac (154529624715740755598603470264139656691103975151692177692488145834556034797756467490130293287456024498434158074902473673325019361659715270206071279170611791638564965884754229831) (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418325214381 : Int) * 119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 ≤ (154529624715620781731374442112524150009513444826011723547029635336273984111094078575027232568623129372960189527058554028333829628640310126824132168560975019182456817514128770489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27272197335147724490030128963978764700441630909867192771415629228983563052609026848608319122507182565632035238116564453873452831813056151775844985536868391788310318833901502464 rfl
  have hInt115 : (154529624715620781731374442112524150009513444826011723547029635336273984111094078575027232568623129372960189527058554028333829628640310126824132168560975019182456817514128770489 : Int) * 1099511627776 < ((1418325214381 : Int)+1) * 119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92521991957899524755170814583509859944789973110585363676298746409936513750772315231348625551638005661963467614772927867292571296483965247324009381660626904211689681166098497535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogK : Rat) * L2.lo))) = N3.frac (1418325214381) 1099511627776 := root129_rdn_cert (1418325214381 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418325214383 : Int)-1) * 119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 < (154529624715740755598603470264139656691103975151692177692488145834556034797756467490130293287456024498434158074902473673325019361659715270206071279170611791638564965884754229831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39390670089670920826123460975098271151217579189428592162183655645565254850972646532372552792940915892531556433634140663732433298618579938395430013661764824672031263184027385855 rfl
  have hInt119 : (154529624715740755598603470264139656691103975151692177692488145834556034797756467490130293287456024498434158074902473673325019361659715270206071279170611791638564965884754229831 : Int) * 1099511627776 ≤ (1418325214383 : Int) * 119794189293047249245200943547488624645231604020452556447714375638920076803381342079956944674145188227595502852889492321166024128297021399099854367197495296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80403519203376328419077482572390353494014024831023964285530719993354821952408695547584391881204272335063946419255351657433590829678441460704424353535730471327968736815972614144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) / q11EdgeS000G025082P02LogDown)) + ((q11EdgeS000G025082P02LogK : Rat) * L2.hi))) = N3.frac (1418325214383) 1099511627776 := root129_rup_cert (1418325214383 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P02LogPositive.lo = N3.frac (1418325214381) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082P02LogPositive.hi = N3.frac (1418325214383) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418325214381 : Int) * 1099511627776 = (1418325214381 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogK : Rat) * L2.lo))) = q11EdgeS000G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418325214383 : Int) * 1099511627776 = (1418325214383 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P02LogY * q11EdgeS000G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P02LogY) * q11EdgeS000G025082P02LogP6) / ((1 : Rat) - (q11EdgeS000G025082P02LogY ^ 2))))) + ((q11EdgeS000G025082P02LogUp - q11EdgeS000G025082P02LogDown) / q11EdgeS000G025082P02LogDown)) + ((q11EdgeS000G025082P02LogK : Rat) * L2.hi))) = q11EdgeS000G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P02LogValue : QI := ⟨((1418325214381 : Rat) / 1099511627776), ((1418325214383 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P02LogValue_exact : logI q11EdgeS000G025082P02LogArgument = q11EdgeS000G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P02LogArgument q11EdgeS000G025082P02LogK q11EdgeS000G025082P02LogPositive q11EdgeS000G025082P02LogValue q11EdgeS000G025082P02LogK_exact q11EdgeS000G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02LogArgument = N3.frac (90885474522190449692342744507383471152451001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (90885474522190449692342744507383471152451001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90885474522190449692342744507383471152451000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P02LogPositive.lo = N3.frac (1418325214381) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P02LogPositive.hi = N3.frac (1418325214383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082P02LogValue.lo = N3.frac (1418325214381) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P02LogValue.hi = N3.frac (1418325214383) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418325214381 : Int) * 1099511627776 = (1418325214381 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P02LogPositive.lo = q11EdgeS000G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418325214383 : Int) * 1099511627776 = (1418325214383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082P02LogPositive.hi = q11EdgeS000G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P02AtanMagnitude : Rat := ((9530756092947415305749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082P02AtanReduced : Rat := ((223970576050000000000 : Rat) / 9530756092947415305749)
def q11EdgeS000G025082P02AtanRatio : Rat := ((223970576050000000000 : Rat) / 9530756092947415305749)
def q11EdgeS000G025082P02AtanDown : Rat := ((12919135179 : Rat) / 549755813888)
def q11EdgeS000G025082P02AtanUp : Rat := ((25838270359 : Rat) / 1099511627776)
def q11EdgeS000G025082P02AtanIndex : Nat := 0
theorem q11EdgeS000G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P02AtanArgument = q11EdgeS000G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P02AtanArgument = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (9530756092947415305749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530756092947415305749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P02AtanMagnitude = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530756092947415305749 : Int) * 223970576050000000000 = (9530756092947415305749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P02AtanArgument = q11EdgeS000G025082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P02AtanMagnitude = q11EdgeS000G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P02AtanMagnitude = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (9530756092947415305749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9306785516897415305748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (9530756092947415305749 : Int) = (223970576050000000000 : Int) * 1 * (9530756092947415305749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P02AtanMagnitude) = N3.frac (223970576050000000000) (9530756092947415305749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P02AtanReduced = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hInt14 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 9530756092947415305749 = (223970576050000000000 : Int) * 9530756092947415305749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P02AtanMagnitude) = q11EdgeS000G025082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P02AtanIndex_exact : atIdx q11EdgeS000G025082P02AtanReduced = q11EdgeS000G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P02AtanReduced = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9530756092947415305749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530756092947415305748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 9530756092947415305749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7738991484547415305748 rfl
  have hBridge13 : q11EdgeS000G025082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P02AtanIndex]
theorem q11EdgeS000G025082P02AtanRatio_exact : (q11EdgeS000G025082P02AtanReduced - (q11EdgeS000G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P02AtanReduced * ((q11EdgeS000G025082P02AtanIndex : Rat) / 4)) = q11EdgeS000G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P02AtanReduced = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 9530756092947415305749) * (9530756092947415305749 : Int) = (223970576050000000000 : Int) * 9530756092947415305749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P02AtanReduced - ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (9530756092947415305749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9530756092947415305749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P02AtanReduced * ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P02AtanReduced * ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (9530756092947415305749 : Int) = (223970576050000000000 : Int) * 9530756092947415305749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P02AtanReduced - ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P02AtanReduced * ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (9530756092947415305749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P02AtanRatio = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hInt35 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9530756092947415305749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 9530756092947415305749 = (223970576050000000000 : Int) * 9530756092947415305749 := rfl
  have hBridge38 : ((q11EdgeS000G025082P02AtanReduced - ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P02AtanReduced * ((q11EdgeS000G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P02AtanDown_exact : rdn q11EdgeS000G025082P02AtanRatio = q11EdgeS000G025082P02AtanDown := by
  have hBridge1 : q11EdgeS000G025082P02AtanRatio = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hInt2 : 0 < (9530756092947415305749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25838270358 : Int) * 9530756092947415305749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932806617550106311858 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((25838270358 : Int)+1) * 9530756092947415305749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8597949475397308993890 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P02AtanRatio) = N3.frac (25838270358) 1099511627776 := root129_rdn_cert (25838270358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25838270358 : Int) * 549755813888 = (12919135179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P02AtanRatio) = q11EdgeS000G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P02AtanUp_exact : rup q11EdgeS000G025082P02AtanRatio = q11EdgeS000G025082P02AtanUp := by
  have hBridge1 : q11EdgeS000G025082P02AtanRatio = N3.frac (223970576050000000000) (9530756092947415305749) := rfl
  have hInt2 : 0 < (9530756092947415305749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25838270359 : Int)-1) * 9530756092947415305749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932806617550106311857 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (25838270359 : Int) * 9530756092947415305749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8597949475397308993891 rfl
  have hBridge5 : (rup q11EdgeS000G025082P02AtanRatio) = N3.frac (25838270359) 1099511627776 := root129_rup_cert (25838270359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P02AtanUp = N3.frac (25838270359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25838270359 : Int) * 1099511627776 = (25838270359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P02AtanRatio) = q11EdgeS000G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P02AtanH0 : Rat := ((970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G025082P02AtanH1 : Rat := ((3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G025082P02AtanH2 : Rat := ((2124899723547298331895397989100429950174146531259990551471305370609546213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G025082P02AtanH3 : Rat := ((1004350997170949742890652074082305165462005611351 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G025082P02AtanH4 : Rat := ((3323043867456270752183615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P02AtanP1 : Rat := ((166904053773275362041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G025082P02AtanP2 : Rat := ((27856963165952393617325289885639623685681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G025082P02AtanP3 : Rat := ((4649440078210269377297560640320910836918212457492974062634921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G025082P02AtanP4 : Rat := ((776010396829228405058730465936742069663575798511478636852080015732654146684433761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G025082P02AtanP5 : Rat := ((129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G025082P02AtanP6 : Rat := ((21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G025082P02AtanH6_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 6 0 = q11EdgeS000G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P02AtanH5_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 5 1 = q11EdgeS000G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-166904053773275362041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH6)) = q11EdgeS000G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 5 0 q11EdgeS000G025082P02AtanH6 q11EdgeS000G025082P02AtanH5 q11EdgeS000G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1316c49d90e8c1b5 : q11EdgeS000G025082P02AtanH4 = N3.frac (3323043867456270752183615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanH4_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 4 2 = q11EdgeS000G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH4 = N3.frac (3323043867456270752183615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1316c49d90e8c1b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-166904053773275362041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-166904053773275362041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH5) = N3.frac (-166904053773275362041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-166904053773275362041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323043867456270752183615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH5)) = N3.frac (3323043867456270752183615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323043867456270752183615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323043867456270752183615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH5)) = q11EdgeS000G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 4 1 q11EdgeS000G025082P02AtanH5 q11EdgeS000G025082P02AtanH4 q11EdgeS000G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c61fd1daa3a8f42e : q11EdgeS000G025082P02AtanH3 = N3.frac (1004350997170949742890652074082305165462005611351) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanH3_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 3 3 = q11EdgeS000G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH3 = N3.frac (1004350997170949742890652074082305165462005611351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c61fd1daa3a8f42e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH4 = N3.frac (3323043867456270752183615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1316c49d90e8c1b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-166904053773275362041 : Int) * (3323043867456270752183615 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-61625499149430482054464058591344364492573135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH4) = N3.frac (-61625499149430482054464058591344364492573135) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-61625499149430482054464058591344364492573135 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004350997170949742890652074082305165462005611351 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH4)) = N3.frac (1004350997170949742890652074082305165462005611351) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004350997170949742890652074082305165462005611351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004350997170949742890652074082305165462005611351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH4)) = q11EdgeS000G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 3 2 q11EdgeS000G025082P02AtanH4 q11EdgeS000G025082P02AtanH3 q11EdgeS000G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3227dd82f3f20a27 : q11EdgeS000G025082P02AtanH2 = N3.frac (2124899723547298331895397989100429950174146531259990551471305370609546213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanH2_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 2 4 = q11EdgeS000G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH2 = N3.frac (2124899723547298331895397989100429950174146531259990551471305370609546213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3227dd82f3f20a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH3 = N3.frac (1004350997170949742890652074082305165462005611351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c61fd1daa3a8f42e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-166904053773275362041 : Int) * (1004350997170949742890652074082305165462005611351 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-167630252839062926901363296178777836159006433697701503750418064127391 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH3) = N3.frac (-167630252839062926901363296178777836159006433697701503750418064127391) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-167630252839062926901363296178777836159006433697701503750418064127391 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124899723547298331895397989100429950174146531259990551471305370609546213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH3)) = N3.frac (2124899723547298331895397989100429950174146531259990551471305370609546213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124899723547298331895397989100429950174146531259990551471305370609546213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124899723547298331895397989100429950174146531259990551471305370609546213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH3)) = q11EdgeS000G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 2 3 q11EdgeS000G025082P02AtanH3 q11EdgeS000G025082P02AtanH2 q11EdgeS000G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6469bc7a12befd5 : q11EdgeS000G025082P02AtanH1 = N3.frac (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanH1_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 1 5 = q11EdgeS000G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH1 = N3.frac (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f6469bc7a12befd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH2 = N3.frac (2124899723547298331895397989100429950174146531259990551471305370609546213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3227dd82f3f20a27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-166904053773275362041 : Int) * (2124899723547298331895397989100429950174146531259990551471305370609546213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-354654377721756231820339026812760840490071453512856369740519497142613249121465817708295500733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH2) = N3.frac (-354654377721756231820339026812760840490071453512856369740519497142613249121465817708295500733) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-354654377721756231820339026812760840490071453512856369740519497142613249121465817708295500733 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH2)) = N3.frac (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH2)) = q11EdgeS000G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 1 4 q11EdgeS000G025082P02AtanH2 q11EdgeS000G025082P02AtanH1 q11EdgeS000G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b085df25e867f81 : q11EdgeS000G025082P02AtanH0 = N3.frac (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanH0_exact : hsum (-q11EdgeS000G025082P02AtanDown ^ 2) 0 6 = q11EdgeS000G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge8 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (-166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P02AtanH0 = N3.frac (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b085df25e867f81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P02AtanH1 = N3.frac (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f6469bc7a12befd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-166904053773275362041 : Int) * (3211260290107265909906427095713614702330253383714896260693946484522457294727427054729845439554761 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-178657453380015649517566090077056973990008467485395838007921986781589492575201824423858873361298560022004531373409067 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH1) = N3.frac (-178657453380015649517566090077056973990008467485395838007921986781589492575201824423858873361298560022004531373409067) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-178657453380015649517566090077056973990008467485395838007921986781589492575201824423858873361298560022004531373409067 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH1)) = N3.frac (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P02AtanDown ^ 2)) * q11EdgeS000G025082P02AtanH1)) = q11EdgeS000G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P02AtanDown ^ 2) 0 5 q11EdgeS000G025082P02AtanH1 q11EdgeS000G025082P02AtanH0 q11EdgeS000G025082P02AtanH1_exact hBridge33
theorem q11EdgeS000G025082P02AtanP0_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6adaf8bd5a30f030 : q11EdgeS000G025082P02AtanP1 = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP1_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP1 = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6adaf8bd5a30f030
  have hBridge2 : q11EdgeS000G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP0 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166904053773275362041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (166904053773275362041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP0 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 0 q11EdgeS000G025082P02AtanP0 q11EdgeS000G025082P02AtanP1 q11EdgeS000G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b21da4483e52947 : q11EdgeS000G025082P02AtanP2 = N3.frac (27856963165952393617325289885639623685681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP2_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP2 = N3.frac (27856963165952393617325289885639623685681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b21da4483e52947
  have hBridge2 : q11EdgeS000G025082P02AtanP1 = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6adaf8bd5a30f030
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166904053773275362041 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (27856963165952393617325289885639623685681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP1 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (27856963165952393617325289885639623685681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27856963165952393617325289885639623685681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (27856963165952393617325289885639623685681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP1 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 1 q11EdgeS000G025082P02AtanP1 q11EdgeS000G025082P02AtanP2 q11EdgeS000G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bbe3fc9bee5e6e29 : q11EdgeS000G025082P02AtanP3 = N3.frac (4649440078210269377297560640320910836918212457492974062634921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP3_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP3 = N3.frac (4649440078210269377297560640320910836918212457492974062634921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbe3fc9bee5e6e29
  have hBridge2 : q11EdgeS000G025082P02AtanP2 = N3.frac (27856963165952393617325289885639623685681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b21da4483e52947
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27856963165952393617325289885639623685681 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4649440078210269377297560640320910836918212457492974062634921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP2 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (4649440078210269377297560640320910836918212457492974062634921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4649440078210269377297560640320910836918212457492974062634921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4649440078210269377297560640320910836918212457492974062634921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP2 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 2 q11EdgeS000G025082P02AtanP2 q11EdgeS000G025082P02AtanP3 q11EdgeS000G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f1d9fc45e6a2312f : q11EdgeS000G025082P02AtanP4 = N3.frac (776010396829228405058730465936742069663575798511478636852080015732654146684433761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP4_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP4 = N3.frac (776010396829228405058730465936742069663575798511478636852080015732654146684433761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f1d9fc45e6a2312f
  have hBridge2 : q11EdgeS000G025082P02AtanP3 = N3.frac (4649440078210269377297560640320910836918212457492974062634921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbe3fc9bee5e6e29
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4649440078210269377297560640320910836918212457492974062634921 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (776010396829228405058730465936742069663575798511478636852080015732654146684433761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP3 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (776010396829228405058730465936742069663575798511478636852080015732654146684433761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776010396829228405058730465936742069663575798511478636852080015732654146684433761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (776010396829228405058730465936742069663575798511478636852080015732654146684433761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP3 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 3 q11EdgeS000G025082P02AtanP3 q11EdgeS000G025082P02AtanP4 q11EdgeS000G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_614f1b18f40df9d9 : q11EdgeS000G025082P02AtanP5 = N3.frac (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP5_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP5 = N3.frac (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_614f1b18f40df9d9
  have hBridge2 : q11EdgeS000G025082P02AtanP4 = N3.frac (776010396829228405058730465936742069663575798511478636852080015732654146684433761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f1d9fc45e6a2312f
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776010396829228405058730465936742069663575798511478636852080015732654146684433761 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP4 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP4 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 4 q11EdgeS000G025082P02AtanP4 q11EdgeS000G025082P02AtanP5 q11EdgeS000G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_586688e347a8a664 : q11EdgeS000G025082P02AtanP6 = N3.frac (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanP6_exact : (q11EdgeS000G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P02AtanP6 = N3.frac (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_586688e347a8a664
  have hBridge2 : q11EdgeS000G025082P02AtanP5 = N3.frac (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_614f1b18f40df9d9
  have hBridge3 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12919135179 : Int) * (12919135179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166904053773275362041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P02AtanDown ^ 2) = (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanDown) := pow_two q11EdgeS000G025082P02AtanDown
  have hBridge10 : (q11EdgeS000G025082P02AtanDown ^ 2) = N3.frac (166904053773275362041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129519281001006290222729491171891489957529989367414370178136627912113080258457617864178769316358266201 : Int) * (166904053773275362041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P02AtanP5 * (q11EdgeS000G025082P02AtanDown ^ 2)) = N3.frac (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P02AtanP5 * (q11EdgeS000G025082P02AtanDown ^ 2)) = q11EdgeS000G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P02AtanDown ^ 2) 5 q11EdgeS000G025082P02AtanP5 q11EdgeS000G025082P02AtanP6 q11EdgeS000G025082P02AtanP5_exact hBridge19
def q11EdgeS000G025082P02AtanSeries : QI := ⟨((49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Rat) / (5005 * 2 ^ 507)), ((49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G025082P02AtanShifted : QI := ⟨((49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Rat) / (5005 * 2 ^ 507)), ((49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G025082P02AtanPositive : QI := ⟨((61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G025082P02AtanValue : QI := ⟨((850637655273 : Rat) / 549755813888), ((425318827637 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d81bdd546f4147e8 : q11EdgeS000G025082P02AtanSeries.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e210ad1b9d77d570 : q11EdgeS000G025082P02AtanSeries.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanSeries_exact : atser q11EdgeS000G025082P02AtanRatio = q11EdgeS000G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P02AtanRatio q11EdgeS000G025082P02AtanDown q11EdgeS000G025082P02AtanUp q11EdgeS000G025082P02AtanH0 q11EdgeS000G025082P02AtanP6 q11EdgeS000G025082P02AtanSeries
    q11EdgeS000G025082P02AtanDown_exact q11EdgeS000G025082P02AtanUp_exact q11EdgeS000G025082P02AtanH0_exact q11EdgeS000G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02AtanDown = N3.frac (12919135179) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082P02AtanUp = N3.frac (25838270359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P02AtanH0 = N3.frac (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b085df25e867f81
  have hBridge7 : q11EdgeS000G025082P02AtanP6 = N3.frac (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_586688e347a8a664
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12919135179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12919135179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12919135179 : Int) * (970686775225779952141037981977461587183174767156783210060238027493832994957116067640823661647003022829453309149786537173 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (12540433665609439447418220162540191976099328651280331777565767810109147050701407785844708503719389832155330363574969832732295508967 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) = N3.frac (12540433665609439447418220162540191976099328651280331777565767810109147050701407785844708503719389832155330363574969832732295508967) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12919135179 : Int) * (21617293040867915824010976756515875163272658354144282755375562853849195500953012016447144421629500837252573013241328676241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) = N3.frac (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat)) = N3.frac (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12540433665609439447418220162540191976099328651280331777565767810109147050701407785844708503719389832155330363574969832732295508967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) - ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat))) = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12540433665609439447418220162540191976099328651280331777565767810109147050701407785844708503719389832155330363574969832732295508967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (279276730999028576014390982697255560293808169311873643786695485422088777157210585567692030091567292770759669723632082117926604582139 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (49271475654439285365576698679227611750800402979524332331631609178582844168016675080480732493012829876841807601430240289072647782743475645577191271708534139 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) + ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat))) = N3.frac (49271475654439285365576698679227611750800402979524332331631609178582844168016675080480732493012829876841807601430240289072647782743475645577191271708534139) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25838270359 : Int) * 549755813888 - (12919135179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G025082P02AtanUp - q11EdgeS000G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((49271475654439285365576698679227611750800402979524332331631609178582844168016675080480732493012829876841807601430240289072647782743475645577191271708534139 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) + ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P02AtanUp - q11EdgeS000G025082P02AtanDown)) = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P02AtanSeries.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d81bdd546f4147e8
  have hBridge52 : q11EdgeS000G025082P02AtanSeries.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e210ad1b9d77d570
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) - ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat))) = q11EdgeS000G025082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanH0) + ((q11EdgeS000G025082P02AtanDown * q11EdgeS000G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P02AtanUp - q11EdgeS000G025082P02AtanDown)) = q11EdgeS000G025082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9bd4d8f4b7201d2e : q11EdgeS000G025082P02AtanShifted.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71535769df9a1d9f : q11EdgeS000G025082P02AtanShifted.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanShifted_exact : atanS q11EdgeS000G025082P02AtanReduced = q11EdgeS000G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P02AtanReduced q11EdgeS000G025082P02AtanRatio q11EdgeS000G025082P02AtanIndex q11EdgeS000G025082P02AtanSeries q11EdgeS000G025082P02AtanShifted
    q11EdgeS000G025082P02AtanIndex_exact q11EdgeS000G025082P02AtanRatio_exact q11EdgeS000G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02AtanSeries.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d81bdd546f4147e8
  have hBridge5 : q11EdgeS000G025082P02AtanSeries.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e210ad1b9d77d570
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P02AtanSeries.lo) = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P02AtanSeries.hi) = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P02AtanShifted.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bd4d8f4b7201d2e
  have hBridge17 : q11EdgeS000G025082P02AtanShifted.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71535769df9a1d9f
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P02AtanSeries.lo) = q11EdgeS000G025082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P02AtanSeries.hi) = q11EdgeS000G025082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8b39bedf2dfa7ccd : q11EdgeS000G025082P02AtanPositive.lo = N3.frac (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce44a1530dcbf84b : q11EdgeS000G025082P02AtanPositive.hi = N3.frac (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P02AtanPositive_exact : atanP q11EdgeS000G025082P02AtanMagnitude = q11EdgeS000G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P02AtanMagnitude q11EdgeS000G025082P02AtanReduced q11EdgeS000G025082P02AtanShifted q11EdgeS000G025082P02AtanPositive
    q11EdgeS000G025082P02AtanReduced_exact q11EdgeS000G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02AtanMagnitude = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (9530756092947415305749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9306785516897415305748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P02AtanShifted.lo = N3.frac (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bd4d8f4b7201d2e
  have hBridge24 : q11EdgeS000G025082P02AtanShifted.hi = N3.frac (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71535769df9a1d9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (49271475656346554835099591882116392773153283516666877949800332397583098145424510230968150330989164355092879051095149199016817722635042676616600191136998779 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P02AtanShifted.hi) = N3.frac (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (49271475654439285365361655596358359747269321922847445550205376888212701462300919556705724134601777725954684738259733473639162837056278942346387786180287109 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P02AtanShifted.lo) = N3.frac (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P02AtanPositive.lo = N3.frac (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b39bedf2dfa7ccd
  have hBridge46 : q11EdgeS000G025082P02AtanPositive.hi = N3.frac (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce44a1530dcbf84b
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P02AtanShifted.hi) = q11EdgeS000G025082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P02AtanShifted.lo) = q11EdgeS000G025082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P02AtanValue_exact : atanI q11EdgeS000G025082P02AtanArgument = q11EdgeS000G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P02AtanArgument q11EdgeS000G025082P02AtanMagnitude q11EdgeS000G025082P02AtanPositive q11EdgeS000G025082P02AtanValue
    q11EdgeS000G025082P02AtanMagnitude_exact q11EdgeS000G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02AtanArgument = N3.frac (9530756092947415305749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (9530756092947415305749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530756092947415305749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P02AtanPositive.lo = N3.frac (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b39bedf2dfa7ccd
  have hBridge10 : q11EdgeS000G025082P02AtanPositive.hi = N3.frac (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce44a1530dcbf84b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1701275310546 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11962460354430699053179578381633687707786667156034660058848676535400324610373643802252199612883298315613118900446103196706969594951496118970726849296051749133473697234944 rfl
  have hInt13 : (61889466458473877539845580030502027914071177271064894130596920408805639635822714748934220759236978595960639160616971372082905316426471494105748974296557404184681992545969 : Int) * 1099511627776 < ((1701275310546 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28035879471058046209066550604260193534508971126303082302879529756887638404776249135225258424448611612463511602626255581127826227832088823001707917756748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P02AtanPositive.lo) = N3.frac (1701275310546) 1099511627776 := root129_rdn_cert (1701275310546 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1701275310548 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11962460578833678015737444549026071105682319366025070595182290564895859416963026341430466677845443592718378295478496851376843845335447551402993538486023023354471207927807 rfl
  have hInt17 : (61889466458510255818200668475802529826453497881696791065182020645913022254093521435040863710687914725785092229780746852764579799004294449308365420240856944914746803099983 : Int) * 1099511627776 ≤ (1701275310548 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28035879246655067246508684436867810136613318916312671766545915727392103598186866596046991359486466335358252207593861926457951977448137390569441228566776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G025082P02AtanPositive.hi) = N3.frac (1701275310548) 1099511627776 := root129_rup_cert (1701275310548 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P02AtanValue.lo = N3.frac (850637655273) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082P02AtanValue.hi = N3.frac (425318827637) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701275310546 : Int) * 549755813888 = (850637655273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P02AtanPositive.lo) = q11EdgeS000G025082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701275310548 : Int) * 274877906944 = (425318827637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P02AtanPositive.hi) = q11EdgeS000G025082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P02 : EV := ⟨⟨((-667601699301 : Rat) / 1099511627776), ((-333800849649 : Rat) / 549755813888)⟩, ⟨((1418325214381 : Rat) / 2199023255552), ((1418325214383 : Rat) / 2199023255552)⟩, ⟨((850637655273 : Rat) / 549755813888), ((425318827637 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G025082P02AtU_exact : edge q11EdgeS000G025082P02U q11EdgeS000G025082Y = q11EdgeS000G025082P02 := by
  refine q11Edge082_exact q11EdgeS000G025082P02U q11EdgeS000G025082Y q11EdgeS000G025082P02LogArgument q11EdgeS000G025082P02AtanArgument q11EdgeS000G025082P02LogValue q11EdgeS000G025082P02AtanValue q11EdgeS000G025082P02
    q11EdgeS000G025082P02LogArgument_exact q11EdgeS000G025082P02AtanArgument_exact q11EdgeS000G025082P02LogValue_exact q11EdgeS000G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P02U = N3.frac (9530756092947415305749) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (9530756092947415305749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530756092947415305749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P02LogValue.lo = N3.frac (1418325214381) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P02LogValue.hi = N3.frac (1418325214383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418325214381 : Int) * (2199023255552 : Int) = (1418325214381 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) = N3.frac (1418325214381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418325214383 : Int) * (2199023255552 : Int) = (1418325214383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) = N3.frac (1418325214383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P02AtanValue.lo = N3.frac (850637655273) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082P02AtanValue.hi = N3.frac (425318827637) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418325214381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780698041171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780698041171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9530756092947415305749 : Int) * (-780698041171 : Int) * (10999323261051877710255368437760000 : Int) = (-7440642612642620337105668354992079 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7440642612642620337105668354992079) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (850637655273 : Int) * (4296610648848389730568503296 : Int) = (297684071345804890643203125 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.lo) = N3.frac (297684071345804890643203125) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7440642612642620337105668354992079 : Int) * 4296610648848389730568503296 + (297684071345804890643203125 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (-6678571389997359817059068354992079 : Int) * 10999323261051877710255368437760000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.lo)) = N3.frac (-6678571389997359817059068354992079) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418325214383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780698041169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780698041169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9530756092947415305749 : Int) * (-780698041169 : Int) * (10999323261051877710255368437760000 : Int) = (-7440642612623558824919773524380581 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7440642612623558824919773524380581) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (425318827637 : Int) * (2148305324424194865284251648 : Int) = (148842035673077422334140625 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.hi) = N3.frac (148842035673077422334140625) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7440642612623558824919773524380581 : Int) * 2148305324424194865284251648 + (148842035673077422334140625 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (-6678571389977402422568973524380581 : Int) * 10999323261051877710255368437760000 * 2148305324424194865284251648 := rfl
  have hBridge77 : ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.hi)) = N3.frac (-6678571389977402422568973524380581) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-667601699301 : Int) * 10999323261051877710255368437760000 ≤ (-6678571389997359817059068354992079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5030371286339063567026257129373696 rfl
  have hInt80 : (-6678571389997359817059068354992079 : Int) * 1099511627776 < ((-667601699301 : Int)+1) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5968951974712814143229111308386303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.lo))) = N3.frac (-667601699301) 1099511627776 := root129_rdn_cert (-667601699301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-667601699298 : Int)-1) * 10999323261051877710255368437760000 < (-6678571389977402422568973524380581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4975112066207248860766679695622143 rfl
  have hInt84 : (-6678571389977402422568973524380581 : Int) * 1099511627776 ≤ (-667601699298 : Int) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6024211194844628849488688742137856 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.hi))) = N3.frac (-667601699298) 1099511627776 := root129_rup_cert (-667601699298 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P02.g.lo = N3.frac (-667601699301) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-667601699301 : Int) * 1099511627776 = (-667601699301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.lo))) = q11EdgeS000G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P02.g.hi = N3.frac (-333800849649) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-667601699298 : Int) * 549755813888 = (-333800849649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P02AtanValue.hi))) = q11EdgeS000G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P02.l.lo = N3.frac (1418325214381) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418325214381 : Int) * 2199023255552 = (1418325214381 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.lo) = q11EdgeS000G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P02.l.hi = N3.frac (1418325214383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418325214383 : Int) * 2199023255552 = (1418325214383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P02LogValue.hi) = q11EdgeS000G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P02.a.lo = N3.frac (850637655273) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850637655273 : Int) * 549755813888 = (850637655273 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082P02AtanValue.lo = q11EdgeS000G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P02.a.hi = N3.frac (425318827637) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425318827637 : Int) * 274877906944 = (425318827637 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G025082P02AtanValue.hi = q11EdgeS000G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P02_exact : edge (q11EdgeS000G025082X - pinnedEdge 2) q11EdgeS000G025082Y = q11EdgeS000G025082P02 := by
  rw [q11EdgeS000G025082P02U_exact]
  exact q11EdgeS000G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
