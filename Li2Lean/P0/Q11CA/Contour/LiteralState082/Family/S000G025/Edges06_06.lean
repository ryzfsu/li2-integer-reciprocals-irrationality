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
def q11EdgeS000G025082P06U : Rat := ((7029799535693812803249 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082P06LogArgument : Rat := ((49468244330977114902397609584382235584956001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082P06AtanArgument : Rat := ((7029799535693812803249 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082P06U_exact : q11EdgeS000G025082X - pinnedEdge 6 = q11EdgeS000G025082P06U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (32 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (7029799535693812803249 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 6) = N3.frac (7029799535693812803249) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P06U = N3.frac (7029799535693812803249) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7029799535693812803249 : Int) * 5001913114507205005000 = (7029799535693812803249 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 6) = q11EdgeS000G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P06LogArgument_exact : q11EdgeS000G025082P06U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P06LogArgument := by
  have hBridge1 : q11EdgeS000G025082P06U = N3.frac (7029799535693812803249) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7029799535693812803249 : Int) * (7029799535693812803249 : Int) * (25019134805079167728249128057097050025000000 : Int) = (49418081512040946068795109584382235584956001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082P06U * q11EdgeS000G025082P06U) = N3.frac (49418081512040946068795109584382235584956001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06U ^ 2) = (q11EdgeS000G025082P06U * q11EdgeS000G025082P06U) := pow_two q11EdgeS000G025082P06U
  have hBridge8 : (q11EdgeS000G025082P06U ^ 2) = N3.frac (49418081512040946068795109584382235584956001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49418081512040946068795109584382235584956001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P06U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P06LogArgument = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 = (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P06U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P06AtanArgument_exact : q11EdgeS000G025082P06U / q11EdgeS000G025082Y = q11EdgeS000G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P06U = N3.frac (7029799535693812803249) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7029799535693812803249 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (7029799535693812803249 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P06U / q11EdgeS000G025082Y) = N3.frac (7029799535693812803249) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P06AtanArgument = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7029799535693812803249 : Int) * 223970576050000000000 = (7029799535693812803249 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P06U / q11EdgeS000G025082Y) = q11EdgeS000G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P06LogK : Int := 1
def q11EdgeS000G025082P06LogDown : Rat := ((1086986226169 : Rat) / 1099511627776)
def q11EdgeS000G025082P06LogUp : Rat := ((543493113085 : Rat) / 549755813888)
def q11EdgeS000G025082P06LogY : Rat := ((-12525401607 : Rat) / 2186497853945)
theorem q11EdgeS000G025082P06LogK_exact : logRed q11EdgeS000G025082P06LogArgument = q11EdgeS000G025082P06LogK := by
  have hBridge1 : q11EdgeS000G025082P06LogArgument = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9159254115296918614734496070177626276044001 : Int) * 49468244330977114902397609584382235584956001 + (-18109827697680127284597600596268365265144237 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P06LogArgument.num = (49468244330977114902397609584382235584956001 : Int) ∧ q11EdgeS000G025082P06LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (9159254115296918614734496070177626276044001) (-18109827697680127284597600596268365265144237) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49468244330977114902397609584382235584956001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49468244330977114902397609584382235584956001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49468244330977114902397609584382235584956001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49468244330977114902397609584382235584956001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P06LogArgument / pow2z (1 : Int)) = N3.frac (49468244330977114902397609584382235584956001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50038269610158335456498256114194100050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50038269610158335456498256114194100049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49468244330977114902397609584382235584956001 : Int) * 3 ≤ (4 : Int) * 50038269610158335456498256114194100050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51748345447701997118800195703629693445131997 rfl
  have hBridge42 : (q11EdgeS000G025082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50038269610158335456498256114194100050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50038269610158335456498256114194100049999999 rfl
  have hInt45 : (2 : Int) * 50038269610158335456498256114194100050000000 ≤ (49468244330977114902397609584382235584956001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48328193772614673794196316524758506654868003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49468244330977114902397609584382235584956001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G025082P06LogDown_exact : rdn (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK) = q11EdgeS000G025082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogArgument = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49468244330977114902397609584382235584956001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK) = N3.frac (49468244330977114902397609584382235584956001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50038269610158335456498256114194100050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086986226169 : Int) * 50038269610158335456498256114194100050000000 ≤ (49468244330977114902397609584382235584956001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 563822521597797997975547278169988399483776 rfl
  have hInt18 : (49468244330977114902397609584382235584956001 : Int) * 1099511627776 < ((1086986226169 : Int)+1) * 50038269610158335456498256114194100050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49474447088560537458522708836024111650516223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK)) = N3.frac (1086986226169) 1099511627776 := root129_rdn_cert (1086986226169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P06LogDown = N3.frac (1086986226169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086986226169 : Int) * 1099511627776 = (1086986226169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK)) = q11EdgeS000G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P06LogUp_exact : rup (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK) = q11EdgeS000G025082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogArgument = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49468244330977114902397609584382235584956001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (49468244330977114902397609584382235584956001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK) = N3.frac (49468244330977114902397609584382235584956001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50038269610158335456498256114194100050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086986226170 : Int)-1) * 50038269610158335456498256114194100050000000 < (49468244330977114902397609584382235584956001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563822521597797997975547278169988399483775 rfl
  have hInt18 : (49468244330977114902397609584382235584956001 : Int) * 1099511627776 ≤ (1086986226170 : Int) * 50038269610158335456498256114194100050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49474447088560537458522708836024111650516224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK)) = N3.frac (1086986226170) 1099511627776 := root129_rup_cert (1086986226170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P06LogUp = N3.frac (543493113085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086986226170 : Int) * 549755813888 = (543493113085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P06LogArgument / pow2z q11EdgeS000G025082P06LogK)) = q11EdgeS000G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P06LogY_exact : logCoordinate q11EdgeS000G025082P06LogDown = q11EdgeS000G025082P06LogY := by
  have hBridge1 : q11EdgeS000G025082P06LogDown = N3.frac (1086986226169) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086986226169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12525401607 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P06LogDown - (1 : Rat)) = N3.frac (-12525401607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086986226169 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186497853945 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P06LogDown + (1 : Rat)) = N3.frac (2186497853945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12525401607 : Int) * 1099511627776 * (2186497853945 : Int) = (-12525401607 : Int) * 1099511627776 * (2186497853945 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P06LogDown - (1 : Rat)) / (q11EdgeS000G025082P06LogDown + (1 : Rat))) = N3.frac (-12525401607) (2186497853945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P06LogDown = ((q11EdgeS000G025082P06LogDown - (1 : Rat)) / (q11EdgeS000G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P06LogDown = N3.frac (-12525401607) (2186497853945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt23 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12525401607 : Int) * 2186497853945 = (-12525401607 : Int) * 2186497853945 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P06LogDown = q11EdgeS000G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P06LogH0 : Rat := ((192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068 : Rat) / 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125)
def q11EdgeS000G025082P06LogH1 : Rat := ((40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621 : Rat) / 120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375)
def q11EdgeS000G025082P06LogH2 : Rat := ((1682771830518955887164943872005486839412891527344050024456182948122604076768 : Rat) / 8413661931522593229935071843554149487657648932087926871077958990794071828125)
def q11EdgeS000G025082P06LogH3 : Rat := ((251420098223046705470317834839751204424788759266007 : Rat) / 1759895767602819541784724312038553301192435055598125)
def q11EdgeS000G025082P06LogH4 : Rat := ((52589913489535745816335316 : Rat) / 473296513665302964654239475)
def q11EdgeS000G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P06LogP1 : Rat := ((156885685416638182449 : Rat) / 4780772865306090552063025)
def q11EdgeS000G025082P06LogP2 : Rat := ((24613118288648358474920060204406211637601 : Rat) / 22855789189647007036165250805695497418083572150625)
def q11EdgeS000G025082P06LogP3 : Rat := ((3861445932955390311648082389287607965153464079660712506664849 : Rat) / 109268336773020691297858075890313629709839596520622426897116350529793140625)
def q11EdgeS000G025082P06LogP4 : Rat := ((605805591890996298616889815022263758013551592780860050702229708155730486157035201 : Rat) / 522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625)
def q11EdgeS000G025082P06LogP5 : Rat := ((95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249 : Rat) / 2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625)
def q11EdgeS000G025082P06LogP6 : Rat := ((14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801 : Rat) / 11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625)
theorem q11EdgeS000G025082P06LogH6_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 6 0 = q11EdgeS000G025082P06LogH6 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P06LogH5_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 5 1 = q11EdgeS000G025082P06LogH5 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4780772865306090552063025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH6)) = q11EdgeS000G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 5 0 q11EdgeS000G025082P06LogH6 q11EdgeS000G025082P06LogH5 q11EdgeS000G025082P06LogH6_exact hBridge32
theorem q11EdgeS000G025082P06LogH4_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 4 2 = q11EdgeS000G025082P06LogH4 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH4 = N3.frac (52589913489535745816335316) (473296513665302964654239475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52588501518366996072693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (1 : Int) * (52588501518366996072693275 : Int) = (156885685416638182449 : Int) * 4780772865306090552063025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH5) = N3.frac (156885685416638182449) (52588501518366996072693275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52588501518366996072693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473296513665302964654239475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52588501518366996072693275 + (156885685416638182449 : Int) * 9) * (473296513665302964654239475 : Int) = (52589913489535745816335316 : Int) * 9 * 52588501518366996072693275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH5)) = N3.frac (52589913489535745816335316) (473296513665302964654239475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473296513665302964654239475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473296513665302964654239475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52589913489535745816335316 : Int) * 473296513665302964654239475 = (52589913489535745816335316 : Int) * 473296513665302964654239475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH5)) = q11EdgeS000G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 4 1 q11EdgeS000G025082P06LogH5 q11EdgeS000G025082P06LogH4 q11EdgeS000G025082P06LogH5_exact hBridge32
theorem q11EdgeS000G025082P06LogH3_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 3 3 = q11EdgeS000G025082P06LogH3 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH3 = N3.frac (251420098223046705470317834839751204424788759266007) (1759895767602819541784724312038553301192435055598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH4 = N3.frac (52589913489535745816335316) (473296513665302964654239475) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473296513665302964654239475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251413681086117077397817758862650471598919293656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (52589913489535745816335316 : Int) * (251413681086117077397817758862650471598919293656875 : Int) = (916733847089724642867996728676117981352229876 : Int) * 4780772865306090552063025 * 473296513665302964654239475 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH4) = N3.frac (916733847089724642867996728676117981352229876) (251413681086117077397817758862650471598919293656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251413681086117077397817758862650471598919293656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1759895767602819541784724312038553301192435055598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251413681086117077397817758862650471598919293656875 + (916733847089724642867996728676117981352229876 : Int) * 7) * (1759895767602819541784724312038553301192435055598125 : Int) = (251420098223046705470317834839751204424788759266007 : Int) * 7 * 251413681086117077397817758862650471598919293656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH4)) = N3.frac (251420098223046705470317834839751204424788759266007) (1759895767602819541784724312038553301192435055598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759895767602819541784724312038553301192435055598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1759895767602819541784724312038553301192435055598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251420098223046705470317834839751204424788759266007 : Int) * 1759895767602819541784724312038553301192435055598125 = (251420098223046705470317834839751204424788759266007 : Int) * 1759895767602819541784724312038553301192435055598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH4)) = q11EdgeS000G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 3 2 q11EdgeS000G025082P06LogH4 q11EdgeS000G025082P06LogH3 q11EdgeS000G025082P06LogH4_exact hBridge32
theorem q11EdgeS000G025082P06LogH2_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 2 4 = q11EdgeS000G025082P06LogH2 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH2 = N3.frac (1682771830518955887164943872005486839412891527344050024456182948122604076768) (8413661931522593229935071843554149487657648932087926871077958990794071828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH3 = N3.frac (251420098223046705470317834839751204424788759266007) (1759895767602819541784724312038553301192435055598125) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1759895767602819541784724312038553301192435055598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (251420098223046705470317834839751204424788759266007 : Int) * (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) = (39444214437241177929503294656941881361740926464650240591149963789711143 : Int) * 4780772865306090552063025 * 1759895767602819541784724312038553301192435055598125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH3) = N3.frac (39444214437241177929503294656941881361740926464650240591149963789711143) (8413661931522593229935071843554149487657648932087926871077958990794071828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8413661931522593229935071843554149487657648932087926871077958990794071828125 + (39444214437241177929503294656941881361740926464650240591149963789711143 : Int) * 5) * (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) = (1682771830518955887164943872005486839412891527344050024456182948122604076768 : Int) * 5 * 8413661931522593229935071843554149487657648932087926871077958990794071828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH3)) = N3.frac (1682771830518955887164943872005486839412891527344050024456182948122604076768) (8413661931522593229935071843554149487657648932087926871077958990794071828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1682771830518955887164943872005486839412891527344050024456182948122604076768 : Int) * 8413661931522593229935071843554149487657648932087926871077958990794071828125 = (1682771830518955887164943872005486839412891527344050024456182948122604076768 : Int) * 8413661931522593229935071843554149487657648932087926871077958990794071828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH3)) = q11EdgeS000G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 2 3 q11EdgeS000G025082P06LogH3 q11EdgeS000G025082P06LogH2 q11EdgeS000G025082P06LogH3_exact hBridge32
theorem q11EdgeS000G025082P06LogH1_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 1 5 = q11EdgeS000G025082P06LogH1 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH1 = N3.frac (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621) (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH2 = N3.frac (1682771830518955887164943872005486839412891527344050024456182948122604076768) (8413661931522593229935071843554149487657648932087926871077958990794071828125) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8413661931522593229935071843554149487657648932087926871077958990794071828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (1682771830518955887164943872005486839412891527344050024456182948122604076768 : Int) * (40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125 : Int) = (264002812030777296786449376615743668861243014426444182973291600785492267713568485437457186244832 : Int) * 4780772865306090552063025 * 8413661931522593229935071843554149487657648932087926871077958990794071828125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH2) = N3.frac (264002812030777296786449376615743668861243014426444182973291600785492267713568485437457186244832) (40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125 + (264002812030777296786449376615743668861243014426444182973291600785492267713568485437457186244832 : Int) * 3) * (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 : Int) = (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621 : Int) * 3 * 40223806660082044273597704986945703531817145585729835799458487015219810292336152557718226751967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH2)) = N3.frac (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621) (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621 : Int) * 120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 = (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621 : Int) * 120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH2)) = q11EdgeS000G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 1 4 q11EdgeS000G025082P06LogH2 q11EdgeS000G025082P06LogH1 q11EdgeS000G025082P06LogH2_exact hBridge32
theorem q11EdgeS000G025082P06LogH0_exact : hsum (q11EdgeS000G025082P06LogY ^ 2) 0 6 = q11EdgeS000G025082P06LogH0 := by
  have hBridge1 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt2 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge6 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge8 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P06LogH0 = N3.frac (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068) (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P06LogH1 = N3.frac (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621) (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375) := rfl
  have hInt19 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156885685416638182449 : Int) * (40224598668518136605488064335075550762823729314773115132007406890022166769139293263174539123526312621 : Int) * (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) = (2103554577573219825089143868011746330435643498907758282581292782808077336741696693341328191410385125116324923680136462943 : Int) * 4780772865306090552063025 * 120671419980246132820793114960837110595451436757189507398375461045659430877008457673154680255902734375 := rfl
  have hBridge23 : ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH1) = N3.frac (2103554577573219825089143868011746330435643498907758282581292782808077336741696693341328191410385125116324923680136462943) (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 + (2103554577573219825089143868011746330435643498907758282581292782808077336741696693341328191410385125116324923680136462943 : Int) * 1) * (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) = (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068 : Int) * 1 * 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH1)) = N3.frac (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068) (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068 : Int) * 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 = (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068 : Int) * 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P06LogY ^ 2) * q11EdgeS000G025082P06LogH1)) = q11EdgeS000G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 0 5 q11EdgeS000G025082P06LogH1 q11EdgeS000G025082P06LogH0 q11EdgeS000G025082P06LogH1_exact hBridge32
theorem q11EdgeS000G025082P06LogP0_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P06LogP0 := by
  have hBridge1 : q11EdgeS000G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P06LogP1_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P06LogP1 := by
  have hBridge1 : q11EdgeS000G025082P06LogP1 = N3.frac (156885685416638182449) (4780772865306090552063025) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (156885685416638182449 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 1 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP0 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156885685416638182449 : Int) * 4780772865306090552063025 = (156885685416638182449 : Int) * 4780772865306090552063025 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP0 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 0 q11EdgeS000G025082P06LogP0 q11EdgeS000G025082P06LogP1 q11EdgeS000G025082P06LogP0_exact hBridge19
theorem q11EdgeS000G025082P06LogP2_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P06LogP2 := by
  have hBridge1 : q11EdgeS000G025082P06LogP2 = N3.frac (24613118288648358474920060204406211637601) (22855789189647007036165250805695497418083572150625) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP1 = N3.frac (156885685416638182449) (4780772865306090552063025) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22855789189647007036165250805695497418083572150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156885685416638182449 : Int) * (156885685416638182449 : Int) * (22855789189647007036165250805695497418083572150625 : Int) = (24613118288648358474920060204406211637601 : Int) * 4780772865306090552063025 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP1 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (24613118288648358474920060204406211637601) (22855789189647007036165250805695497418083572150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22855789189647007036165250805695497418083572150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22855789189647007036165250805695497418083572150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24613118288648358474920060204406211637601 : Int) * 22855789189647007036165250805695497418083572150625 = (24613118288648358474920060204406211637601 : Int) * 22855789189647007036165250805695497418083572150625 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP1 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 1 q11EdgeS000G025082P06LogP1 q11EdgeS000G025082P06LogP2 q11EdgeS000G025082P06LogP1_exact hBridge19
theorem q11EdgeS000G025082P06LogP3_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P06LogP3 := by
  have hBridge1 : q11EdgeS000G025082P06LogP3 = N3.frac (3861445932955390311648082389287607965153464079660712506664849) (109268336773020691297858075890313629709839596520622426897116350529793140625) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP2 = N3.frac (24613118288648358474920060204406211637601) (22855789189647007036165250805695497418083572150625) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (22855789189647007036165250805695497418083572150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109268336773020691297858075890313629709839596520622426897116350529793140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24613118288648358474920060204406211637601 : Int) * (156885685416638182449 : Int) * (109268336773020691297858075890313629709839596520622426897116350529793140625 : Int) = (3861445932955390311648082389287607965153464079660712506664849 : Int) * 22855789189647007036165250805695497418083572150625 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP2 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (3861445932955390311648082389287607965153464079660712506664849) (109268336773020691297858075890313629709839596520622426897116350529793140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109268336773020691297858075890313629709839596520622426897116350529793140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109268336773020691297858075890313629709839596520622426897116350529793140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3861445932955390311648082389287607965153464079660712506664849 : Int) * 109268336773020691297858075890313629709839596520622426897116350529793140625 = (3861445932955390311648082389287607965153464079660712506664849 : Int) * 109268336773020691297858075890313629709839596520622426897116350529793140625 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP2 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 2 q11EdgeS000G025082P06LogP2 q11EdgeS000G025082P06LogP3 q11EdgeS000G025082P06LogP2_exact hBridge19
theorem q11EdgeS000G025082P06LogP4_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P06LogP4 := by
  have hBridge1 : q11EdgeS000G025082P06LogP4 = N3.frac (605805591890996298616889815022263758013551592780860050702229708155730486157035201) (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP3 = N3.frac (3861445932955390311648082389287607965153464079660712506664849) (109268336773020691297858075890313629709839596520622426897116350529793140625) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (109268336773020691297858075890313629709839596520622426897116350529793140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3861445932955390311648082389287607965153464079660712506664849 : Int) * (156885685416638182449 : Int) * (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 : Int) = (605805591890996298616889815022263758013551592780860050702229708155730486157035201 : Int) * 109268336773020691297858075890313629709839596520622426897116350529793140625 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP3 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (605805591890996298616889815022263758013551592780860050702229708155730486157035201) (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (605805591890996298616889815022263758013551592780860050702229708155730486157035201 : Int) * 522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 = (605805591890996298616889815022263758013551592780860050702229708155730486157035201 : Int) * 522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP3 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 3 q11EdgeS000G025082P06LogP3 q11EdgeS000G025082P06LogP4 q11EdgeS000G025082P06LogP3_exact hBridge19
theorem q11EdgeS000G025082P06LogP5_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P06LogP5 := by
  have hBridge1 : q11EdgeS000G025082P06LogP5 = N3.frac (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249) (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP4 = N3.frac (605805591890996298616889815022263758013551592780860050702229708155730486157035201) (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605805591890996298616889815022263758013551592780860050702229708155730486157035201 : Int) * (156885685416638182449 : Int) * (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 : Int) = (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249 : Int) * 522387099481584990566203960869424721192430462152335529863097233963893640160209773476860087687890625 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP4 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249) (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249 : Int) * 2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 = (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249 : Int) * 2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP4 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 4 q11EdgeS000G025082P06LogP4 q11EdgeS000G025082P06LogP5 q11EdgeS000G025082P06LogP4_exact hBridge19
theorem q11EdgeS000G025082P06LogP6_exact : (q11EdgeS000G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P06LogP6 := by
  have hBridge1 : q11EdgeS000G025082P06LogP6 = N3.frac (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801) (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625) := rfl
  have hBridge2 : q11EdgeS000G025082P06LogP5 = N3.frac (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249) (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625) := rfl
  have hBridge3 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hInt4 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge8 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge10 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge9.trans hBridge8
  have hInt11 : (2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95042225513051140363880661982818565030806069524516778271060559870972835713824746674363985939153387249 : Int) * (156885685416638182449 : Int) * (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 : Int) = (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801 : Int) * 2497414070387514845761109592722218572194505614323327828979868841293297968167308193302471787290212373528424577148404306640625 * 4780772865306090552063025 := rfl
  have hBridge15 : (q11EdgeS000G025082P06LogP5 * (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801) (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801 : Int) * 11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 = (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801 : Int) * 11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 := rfl
  have hBridge19 : (q11EdgeS000G025082P06LogP5 * (q11EdgeS000G025082P06LogY ^ 2)) = q11EdgeS000G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06LogY ^ 2) 5 q11EdgeS000G025082P06LogP5 q11EdgeS000G025082P06LogP6 q11EdgeS000G025082P06LogP5_exact hBridge19
def q11EdgeS000G025082P06LogPositive : QI := ⟨((374763046669 : Rat) / 549755813888), ((187381523335 : Rat) / 274877906944)⟩
theorem q11EdgeS000G025082P06LogPositive_exact : logPos q11EdgeS000G025082P06LogArgument q11EdgeS000G025082P06LogK = q11EdgeS000G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P06LogArgument q11EdgeS000G025082P06LogK q11EdgeS000G025082P06LogDown q11EdgeS000G025082P06LogUp q11EdgeS000G025082P06LogY q11EdgeS000G025082P06LogH0 q11EdgeS000G025082P06LogP6 q11EdgeS000G025082P06LogPositive
    q11EdgeS000G025082P06LogDown_exact q11EdgeS000G025082P06LogUp_exact q11EdgeS000G025082P06LogY_exact q11EdgeS000G025082P06LogH0_exact q11EdgeS000G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06LogDown = N3.frac (1086986226169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P06LogUp = N3.frac (543493113085) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P06LogY = N3.frac (-12525401607) (2186497853945) := rfl
  have hBridge7 : q11EdgeS000G025082P06LogH0 = N3.frac (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068) (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125) := rfl
  have hBridge8 : q11EdgeS000G025082P06LogP6 = N3.frac (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801) (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086986226169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086986226168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186497853945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186497853944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12525401607 : Int) * 1 < (0 : Int) * 2186497853945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12525401606 rfl
  have hBridge16 : q11EdgeS000G025082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P06LogY) = N3.frac (12525401607) (2186497853945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12525401607) (2186497853945))
  have hInt18 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12525401607 : Int) * (192302986974416216343430527783478841805307367946395150589732482072366751626219472580983668949537763146813808765350811747791068 : Int) * (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) = (-2408672142080252944074864396592044033198695687604718109053642228649321201112419245200545284701296300426287057239315743384536721827446276 : Int) * 2186497853945 * 192300883419838643123605438639610830058976932302896242831449900779583943548882730884290327621346352761688692440427131611328125 := rfl
  have hBridge22 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0) = N3.frac (-2408672142080252944074864396592044033198695687604718109053642228649321201112419245200545284701296300426287057239315743384536721827446276) (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2408672142080252944074864396592044033198695687604718109053642228649321201112419245200545284701296300426287057239315743384536721827446276 : Int) * (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) = (-4817344284160505888149728793184088066397391375209436218107284457298642402224838490401090569402592600852574114478631486769073443654892552 : Int) * 1 * 420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) = N3.frac (-4817344284160505888149728793184088066397391375209436218107284457298642402224838490401090569402592600852574114478631486769073443654892552) (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26105842916354910215467383763955930065681060890636760559060874727796203356604148166895275559035121495622943577719652984602907669962858636542938318169517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12525401607 : Int) * (14910764693137724689684170563021968302435515720080789553140651755700893267606327577218483829919315843381490134245212192801 : Int) * (26105842916354910215467383763955930065681060890636760559060874727796203356604148166895275559035121495622943577719652984602907669962858636542938318169517822265625 : Int) = (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 2186497853945 * 11939569421142265860934253808010970051069468940556106921654202825706127819514422993331951755790920086670912498634701688587989925754209353301025390625 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) = N3.frac (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207) (26105842916354910215467383763955930065681060890636760559060874727796203356604148166895275559035121495622943577719652984602907669962858636542938318169517822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186497853945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12525401607 : Int) * (-12525401607 : Int) * (4780772865306090552063025 : Int) = (156885685416638182449 : Int) * 2186497853945 * 2186497853945 := rfl
  have hBridge37 : (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) = N3.frac (156885685416638182449) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P06LogY ^ 2) = (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogY) := pow_two q11EdgeS000G025082P06LogY
  have hBridge39 : (q11EdgeS000G025082P06LogY ^ 2) = N3.frac (156885685416638182449) (4780772865306090552063025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4780772865306090552063025 - (156885685416638182449 : Int) * 1) * (4780772865306090552063025 : Int) = (4780615979620673913880576 : Int) * 1 * 4780772865306090552063025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2)) = N3.frac (4780615979620673913880576) (4780772865306090552063025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26105842916354910215467383763955930065681060890636760559060874727796203356604148166895275559035121495622943577719652984602907669962858636542938318169517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4780772865306090552063025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26104986227870704387277476709795687685126478559404452679749714494516276721099733790003252508770404301253729458919700063264339700135146700474225052876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4780615979620673913880576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 4780772865306090552063025 * (26104986227870704387277476709795687685126478559404452679749714494516276721099733790003252508770404301253729458919700063264339700135146700474225052876800000000000 : Int) = (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 26105842916354910215467383763955930065681060890636760559060874727796203356604148166895275559035121495622943577719652984602907669962858636542938318169517822265625 * (4780615979620673913880576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))) = N3.frac (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207) (26104986227870704387277476709795687685126478559404452679749714494516276721099733790003252508770404301253729458919700063264339700135146700474225052876800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26104986227870704387277476709795687685126478559404452679749714494516276721099733790003252508770404301253729458919700063264339700135146700474225052876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * (13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 : Int) = (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 1 * 26104986227870704387277476709795687685126478559404452679749714494516276721099733790003252508770404301253729458919700063264339700135146700474225052876800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2)))) = N3.frac (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207) (13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G025082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G025082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G025082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543493113085 : Int) * 1099511627776 - (1086986226169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086986226169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086986226169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086986226169 : Int) = (1 : Int) * 1099511627776 * (1086986226169 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) / q11EdgeS000G025082P06LogDown) = N3.frac (1) (1086986226169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4817344284160505888149728793184088066397391375209436218107284457298642402224838490401090569402592600852574114478631486769073443654892552 : Int) * 13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 - (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125) * (201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000 : Int) = (-2302987306419203098097230311200014250323027570341338719591542280144407332277742522591796807399807422495833436389195798236481470610502527096568169245615508147583 : Int) * 420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 * 13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) = N3.frac (-2302987306419203098097230311200014250323027570341338719591542280144407332277742522591796807399807422495833436389195798236481470610502527096568169245615508147583) (201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2302987306419203098097230311200014250323027570341338719591542280144407332277742522591796807399807422495833436389195798236481470610502527096568169245615508147583 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000) * (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Int) = (6690694054301641045423415997503943029768373697547404382493440949011789169264282609295052652943471756214540998145221806488488960003355807532529295925744437577560683947869 : Int) * 201008393954604423782036570665426795175473884907414285634072801607775330752467950183025044317532113119653716833681690487135415691040629593651532907151360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogK : Rat) * L2.lo)) = N3.frac (6690694054301641045423415997503943029768373697547404382493440949011789169264282609295052652943471756214540998145221806488488960003355807532529295925744437577560683947869) (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4817344284160505888149728793184088066397391375209436218107284457298642402224838490401090569402592600852574114478631486769073443654892552 : Int) * 13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 + (186763316049026118700493686292537456551628870614173683638736731397883339945411776479060813953374913345031076841529626531765639231207 : Int) * 420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125) * (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) = (-11514936532096015490486151527238520580065115571830665908906943091771190586805965332593527401725002760885753604170613642362670697917726801887278360336169099132037 : Int) * 420465468909204825627944022956439460193933160262542181658968798407343475039612118280971773458394756884985250035167068027321015163720703125 * 13052493113935352193638738354897843842563239279702226339874857247258138360549866895001626254385202150626864729459850031632169850067573350237112526438400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) = N3.frac (-11514936532096015490486151527238520580065115571830665908906943091771190586805965332593527401725002760885753604170613642362670697917726801887278360336169099132037) (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086986226169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11514936532096015490486151527238520580065115571830665908906943091771190586805965332593527401725002760885753604170613642362670697917726801887278360336169099132037 : Int) * 1086986226169 + (1 : Int) * 1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000) * (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) = (-11514936531171402146198233693286570631999026246192605497546919824419760435513059291488054709223469317761055339861425811402836889496068692640967701468969099132037 : Int) * 1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 * 1086986226169 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) / q11EdgeS000G025082P06LogDown)) = N3.frac (-11514936531171402146198233693286570631999026246192605497546919824419760435513059291488054709223469317761055339861425811402836889496068692640967701468969099132037) (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11514936531171402146198233693286570631999026246192605497546919824419760435513059291488054709223469317761055339861425811402836889496068692640967701468969099132037 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000) * (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Int) = (6690694054310670472623542558368069228386794541872025691832192521285610923698325747278546851981927884589865578845145768845694419453793819205161622324321699194495602546851 : Int) * 1005041969773022118910182853327133975877369424537071428170364008038876653762339750915125221587660565598268584168408452435677078455203147968257664535756800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) / q11EdgeS000G025082P06LogDown)) + ((q11EdgeS000G025082P06LogK : Rat) * L2.hi)) = N3.frac (6690694054310670472623542558368069228386794541872025691832192521285610923698325747278546851981927884589865578845145768845694419453793819205161622324321699194495602546851) (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749526093338 : Int) * 9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 ≤ (6690694054301641045423415997503943029768373697547404382493440949011789169264282609295052652943471756214540998145221806488488960003355807532529295925744437577560683947869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3613693138387992609609698058014923810778980659770624956297806231619126746194531320343617063231703581383371077680640767534325645721989151090208541065369858941318116409344 rfl
  have hInt115 : (6690694054301641045423415997503943029768373697547404382493440949011789169264282609295052652943471756214540998145221806488488960003355807532529295925744437577560683947869 : Int) * 1099511627776 < ((749526093338 : Int)+1) * 9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6201169847676676520372556369007868922398455126724213209428404784385528075703317809686902678835294129537220564588973025782833323567104090787307714166630141058681883590655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogK : Rat) * L2.lo))) = N3.frac (749526093338) 1099511627776 := root129_rdn_cert (749526093338 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749526093340 : Int)-1) * 9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 < (6690694054310670472623542558368069228386794541872025691832192521285610923698325747278546851981927884589865578845145768845694419453793819205161622324321699194495602546851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3726790351019368528555577437819115919574212059102958217040662025869388197531363195339329053080657868180848686209751657042227286793753538470112976770087975562074312933375 rfl
  have hInt119 : (6690694054310670472623542558368069228386794541872025691832192521285610923698325747278546851981927884589865578845145768845694419453793819205161622324321699194495602546851 : Int) * 1099511627776 ≤ (749526093340 : Int) * 9814862986064669129982254427022792733177435786494838165726211016004654821897849130030519742066997710920591642269613793317158969289093241877516255232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6088072635045300601426676989203676813603223727391879948685548990135266624366485934691190688986339842739742956059862136274931682495339703407403278461912024437925687066624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) / q11EdgeS000G025082P06LogDown)) + ((q11EdgeS000G025082P06LogK : Rat) * L2.hi))) = N3.frac (749526093340) 1099511627776 := root129_rup_cert (749526093340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P06LogPositive.lo = N3.frac (374763046669) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G025082P06LogPositive.hi = N3.frac (187381523335) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749526093338 : Int) * 549755813888 = (374763046669 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogK : Rat) * L2.lo))) = q11EdgeS000G025082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749526093340 : Int) * 274877906944 = (187381523335 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P06LogY * q11EdgeS000G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P06LogY) * q11EdgeS000G025082P06LogP6) / ((1 : Rat) - (q11EdgeS000G025082P06LogY ^ 2))))) + ((q11EdgeS000G025082P06LogUp - q11EdgeS000G025082P06LogDown) / q11EdgeS000G025082P06LogDown)) + ((q11EdgeS000G025082P06LogK : Rat) * L2.hi))) = q11EdgeS000G025082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P06LogValue : QI := ⟨((374763046669 : Rat) / 549755813888), ((187381523335 : Rat) / 274877906944)⟩
theorem q11EdgeS000G025082P06LogValue_exact : logI q11EdgeS000G025082P06LogArgument = q11EdgeS000G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P06LogArgument q11EdgeS000G025082P06LogK q11EdgeS000G025082P06LogPositive q11EdgeS000G025082P06LogValue q11EdgeS000G025082P06LogK_exact q11EdgeS000G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06LogArgument = N3.frac (49468244330977114902397609584382235584956001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (49468244330977114902397609584382235584956001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49468244330977114902397609584382235584956000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P06LogPositive.lo = N3.frac (374763046669) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G025082P06LogPositive.hi = N3.frac (187381523335) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G025082P06LogValue.lo = N3.frac (374763046669) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G025082P06LogValue.hi = N3.frac (187381523335) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374763046669 : Int) * 549755813888 = (374763046669 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G025082P06LogPositive.lo = q11EdgeS000G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187381523335 : Int) * 274877906944 = (187381523335 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G025082P06LogPositive.hi = q11EdgeS000G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P06AtanMagnitude : Rat := ((7029799535693812803249 : Rat) / 223970576050000000000)
def q11EdgeS000G025082P06AtanReduced : Rat := ((223970576050000000000 : Rat) / 7029799535693812803249)
def q11EdgeS000G025082P06AtanRatio : Rat := ((223970576050000000000 : Rat) / 7029799535693812803249)
def q11EdgeS000G025082P06AtanDown : Rat := ((35030622337 : Rat) / 1099511627776)
def q11EdgeS000G025082P06AtanUp : Rat := ((17515311169 : Rat) / 549755813888)
def q11EdgeS000G025082P06AtanIndex : Nat := 0
theorem q11EdgeS000G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P06AtanArgument = q11EdgeS000G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P06AtanArgument = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (7029799535693812803249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029799535693812803249 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P06AtanMagnitude = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029799535693812803249 : Int) * 223970576050000000000 = (7029799535693812803249 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P06AtanArgument = q11EdgeS000G025082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P06AtanMagnitude = q11EdgeS000G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P06AtanMagnitude = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (7029799535693812803249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805828959643812803248 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (7029799535693812803249 : Int) = (223970576050000000000 : Int) * 1 * (7029799535693812803249 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P06AtanMagnitude) = N3.frac (223970576050000000000) (7029799535693812803249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P06AtanReduced = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hInt14 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 7029799535693812803249 = (223970576050000000000 : Int) * 7029799535693812803249 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P06AtanMagnitude) = q11EdgeS000G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P06AtanIndex_exact : atIdx q11EdgeS000G025082P06AtanReduced = q11EdgeS000G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P06AtanReduced = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7029799535693812803249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029799535693812803248 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 7029799535693812803249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5238034927293812803248 rfl
  have hBridge13 : q11EdgeS000G025082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P06AtanIndex]
theorem q11EdgeS000G025082P06AtanRatio_exact : (q11EdgeS000G025082P06AtanReduced - (q11EdgeS000G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P06AtanReduced * ((q11EdgeS000G025082P06AtanIndex : Rat) / 4)) = q11EdgeS000G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P06AtanReduced = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 7029799535693812803249) * (7029799535693812803249 : Int) = (223970576050000000000 : Int) * 7029799535693812803249 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P06AtanReduced - ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (7029799535693812803249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7029799535693812803249 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P06AtanReduced * ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P06AtanReduced * ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (7029799535693812803249 : Int) = (223970576050000000000 : Int) * 7029799535693812803249 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P06AtanReduced - ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P06AtanReduced * ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (7029799535693812803249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P06AtanRatio = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hInt35 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7029799535693812803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 7029799535693812803249 = (223970576050000000000 : Int) * 7029799535693812803249 := rfl
  have hBridge38 : ((q11EdgeS000G025082P06AtanReduced - ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P06AtanReduced * ((q11EdgeS000G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P06AtanDown_exact : rdn q11EdgeS000G025082P06AtanRatio = q11EdgeS000G025082P06AtanDown := by
  have hBridge1 : q11EdgeS000G025082P06AtanRatio = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hInt2 : 0 < (7029799535693812803249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35030622337 : Int) * 7029799535693812803249 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6955992786608994427087 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((35030622337 : Int)+1) * 7029799535693812803249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73806749084818376161 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P06AtanRatio) = N3.frac (35030622337) 1099511627776 := root129_rdn_cert (35030622337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35030622337 : Int) * 1099511627776 = (35030622337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P06AtanRatio) = q11EdgeS000G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P06AtanUp_exact : rup q11EdgeS000G025082P06AtanRatio = q11EdgeS000G025082P06AtanUp := by
  have hBridge1 : q11EdgeS000G025082P06AtanRatio = N3.frac (223970576050000000000) (7029799535693812803249) := rfl
  have hInt2 : 0 < (7029799535693812803249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35030622338 : Int)-1) * 7029799535693812803249 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6955992786608994427086 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (35030622338 : Int) * 7029799535693812803249 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73806749084818376162 rfl
  have hBridge5 : (rup q11EdgeS000G025082P06AtanRatio) = N3.frac (35030622338) 1099511627776 := root129_rup_cert (35030622338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P06AtanUp = N3.frac (17515311169) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35030622338 : Int) * 549755813888 = (17515311169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P06AtanRatio) = q11EdgeS000G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P06AtanH0 : Rat := ((8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G025082P06AtanH1 : Rat := ((2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G025082P06AtanH2 : Rat := ((1223537946721966531779567870029474761552707230197984805003424456509062467013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G025082P06AtanH3 : Rat := ((144574525412680749906789417815228772249310293884479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G025082P06AtanH4 : Rat := ((13287139715249063211693815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P06AtanP1 : Rat := ((1227144501317523341569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082P06AtanP2 : Rat := ((1505883627113833046191907196579143843381761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082P06AtanP3 : Rat := ((1847936812636827924961708146955255082196881973769951338067723009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082P06AtanP4 : Rat := ((2267685498409513769956813456869335124361570220281745749411533413431309714440787461121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082P06AtanP5 : Rat := ((2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082P06AtanP6 : Rat := ((3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082P06AtanH6_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 6 0 = q11EdgeS000G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P06AtanH5_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 5 1 = q11EdgeS000G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1227144501317523341569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH6)) = q11EdgeS000G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 5 0 q11EdgeS000G025082P06AtanH6 q11EdgeS000G025082P06AtanH5 q11EdgeS000G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7be8ab7a5970a2a : q11EdgeS000G025082P06AtanH4 = N3.frac (13287139715249063211693815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanH4_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 4 2 = q11EdgeS000G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH4 = N3.frac (13287139715249063211693815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7be8ab7a5970a2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1227144501317523341569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1227144501317523341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH5) = N3.frac (-1227144501317523341569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1227144501317523341569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287139715249063211693815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH5)) = N3.frac (13287139715249063211693815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287139715249063211693815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287139715249063211693815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH5)) = q11EdgeS000G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 4 1 q11EdgeS000G025082P06AtanH5 q11EdgeS000G025082P06AtanH4 q11EdgeS000G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18ffd6900bbed957 : q11EdgeS000G025082P06AtanH3 = N3.frac (144574525412680749906789417815228772249310293884479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanH3_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 3 3 = q11EdgeS000G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH3 = N3.frac (144574525412680749906789417815228772249310293884479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18ffd6900bbed957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH4 = N3.frac (13287139715249063211693815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7be8ab7a5970a2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1227144501317523341569 : Int) * (13287139715249063211693815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16305240439805570767911517669035242375289695735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH4) = N3.frac (-16305240439805570767911517669035242375289695735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16305240439805570767911517669035242375289695735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144574525412680749906789417815228772249310293884479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH4)) = N3.frac (144574525412680749906789417815228772249310293884479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144574525412680749906789417815228772249310293884479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144574525412680749906789417815228772249310293884479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH4)) = q11EdgeS000G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 3 2 q11EdgeS000G025082P06AtanH4 q11EdgeS000G025082P06AtanH3 q11EdgeS000G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_efdade1171873757 : q11EdgeS000G025082P06AtanH2 = N3.frac (1223537946721966531779567870029474761552707230197984805003424456509062467013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanH2_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 2 4 = q11EdgeS000G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH2 = N3.frac (1223537946721966531779567870029474761552707230197984805003424456509062467013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efdade1171873757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH3 = N3.frac (144574525412680749906789417815228772249310293884479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18ffd6900bbed957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1227144501317523341569 : Int) * (144574525412680749906789417815228772249310293884479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-177413833890761724331459597073553983147822067363826594969728197344607551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH3) = N3.frac (-177413833890761724331459597073553983147822067363826594969728197344607551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-177413833890761724331459597073553983147822067363826594969728197344607551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223537946721966531779567870029474761552707230197984805003424456509062467013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH3)) = N3.frac (1223537946721966531779567870029474761552707230197984805003424456509062467013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223537946721966531779567870029474761552707230197984805003424456509062467013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223537946721966531779567870029474761552707230197984805003424456509062467013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH3)) = q11EdgeS000G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 2 3 q11EdgeS000G025082P06AtanH3 q11EdgeS000G025082P06AtanH2 q11EdgeS000G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_38e1aaa712a40fb2 : q11EdgeS000G025082P06AtanH1 = N3.frac (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanH1_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 1 5 = q11EdgeS000G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH1 = N3.frac (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38e1aaa712a40fb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH2 = N3.frac (1223537946721966531779567870029474761552707230197984805003424456509062467013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efdade1171873757
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1227144501317523341569 : Int) * (1223537946721966531779567870029474761552707230197984805003424456509062467013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1501457863473194062758970358808582683768277612010563281392320248708583866979312072570326594163397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH2) = N3.frac (-1501457863473194062758970358808582683768277612010563281392320248708583866979312072570326594163397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1501457863473194062758970358808582683768277612010563281392320248708583866979312072570326594163397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH2)) = N3.frac (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH2)) = q11EdgeS000G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 1 4 q11EdgeS000G025082P06AtanH2 q11EdgeS000G025082P06AtanH1 q11EdgeS000G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91070a241a1abe79 : q11EdgeS000G025082P06AtanH0 = N3.frac (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanH0_exact : hsum (-q11EdgeS000G025082P06AtanDown ^ 2) 0 6 = q11EdgeS000G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge8 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (-1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P06AtanH0 = N3.frac (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91070a241a1abe79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P06AtanH1 = N3.frac (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38e1aaa712a40fb2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1227144501317523341569 : Int) * (2465563568625177951103491100267024109682355445709923386007440736785955199409660523203950883817581883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3025602775887197236003750935896759652929561265416165192550950484218334977229935233350596374018458841573384869923435194427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH1) = N3.frac (-3025602775887197236003750935896759652929561265416165192550950484218334977229935233350596374018458841573384869923435194427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3025602775887197236003750935896759652929561265416165192550950484218334977229935233350596374018458841573384869923435194427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH1)) = N3.frac (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P06AtanDown ^ 2)) * q11EdgeS000G025082P06AtanH1)) = q11EdgeS000G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P06AtanDown ^ 2) 0 5 q11EdgeS000G025082P06AtanH1 q11EdgeS000G025082P06AtanH0 q11EdgeS000G025082P06AtanH1_exact hBridge33
theorem q11EdgeS000G025082P06AtanP0_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcce7a06fca2b29b : q11EdgeS000G025082P06AtanP1 = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP1_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP1 = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcce7a06fca2b29b
  have hBridge2 : q11EdgeS000G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP0 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1227144501317523341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1227144501317523341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP0 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 0 q11EdgeS000G025082P06AtanP0 q11EdgeS000G025082P06AtanP1 q11EdgeS000G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4781668a8aa9a591 : q11EdgeS000G025082P06AtanP2 = N3.frac (1505883627113833046191907196579143843381761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP2_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP2 = N3.frac (1505883627113833046191907196579143843381761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4781668a8aa9a591
  have hBridge2 : q11EdgeS000G025082P06AtanP1 = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcce7a06fca2b29b
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1227144501317523341569 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1505883627113833046191907196579143843381761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP1 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (1505883627113833046191907196579143843381761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1505883627113833046191907196579143843381761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1505883627113833046191907196579143843381761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP1 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 1 q11EdgeS000G025082P06AtanP1 q11EdgeS000G025082P06AtanP2 q11EdgeS000G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de237c35e2547360 : q11EdgeS000G025082P06AtanP3 = N3.frac (1847936812636827924961708146955255082196881973769951338067723009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP3_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP3 = N3.frac (1847936812636827924961708146955255082196881973769951338067723009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de237c35e2547360
  have hBridge2 : q11EdgeS000G025082P06AtanP2 = N3.frac (1505883627113833046191907196579143843381761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4781668a8aa9a591
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1505883627113833046191907196579143843381761 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1847936812636827924961708146955255082196881973769951338067723009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP2 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (1847936812636827924961708146955255082196881973769951338067723009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1847936812636827924961708146955255082196881973769951338067723009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1847936812636827924961708146955255082196881973769951338067723009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP2 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 2 q11EdgeS000G025082P06AtanP2 q11EdgeS000G025082P06AtanP3 q11EdgeS000G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1bf16747480dba09 : q11EdgeS000G025082P06AtanP4 = N3.frac (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP4_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP4 = N3.frac (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bf16747480dba09
  have hBridge2 : q11EdgeS000G025082P06AtanP3 = N3.frac (1847936812636827924961708146955255082196881973769951338067723009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de237c35e2547360
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1847936812636827924961708146955255082196881973769951338067723009 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP3 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP3 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 3 q11EdgeS000G025082P06AtanP3 q11EdgeS000G025082P06AtanP4 q11EdgeS000G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6786903e63e96eb3 : q11EdgeS000G025082P06AtanP5 = N3.frac (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP5_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP5 = N3.frac (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6786903e63e96eb3
  have hBridge2 : q11EdgeS000G025082P06AtanP4 = N3.frac (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bf16747480dba09
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2267685498409513769956813456869335124361570220281745749411533413431309714440787461121 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP4 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP4 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 4 q11EdgeS000G025082P06AtanP4 q11EdgeS000G025082P06AtanP5 q11EdgeS000G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20a3b02225ea6f3f : q11EdgeS000G025082P06AtanP6 = N3.frac (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanP6_exact : (q11EdgeS000G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P06AtanP6 = N3.frac (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20a3b02225ea6f3f
  have hBridge2 : q11EdgeS000G025082P06AtanP5 = N3.frac (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6786903e63e96eb3
  have hBridge3 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35030622337 : Int) * (35030622337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227144501317523341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P06AtanDown ^ 2) = (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanDown) := pow_two q11EdgeS000G025082P06AtanDown
  have hBridge10 : (q11EdgeS000G025082P06AtanDown ^ 2) = N3.frac (1227144501317523341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2782777790090722145968834688097211443030789577638690921182186541276003462084898869801796454463855590638849 : Int) * (1227144501317523341569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P06AtanP5 * (q11EdgeS000G025082P06AtanDown ^ 2)) = N3.frac (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P06AtanP5 * (q11EdgeS000G025082P06AtanDown ^ 2)) = q11EdgeS000G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P06AtanDown ^ 2) 5 q11EdgeS000G025082P06AtanP5 q11EdgeS000G025082P06AtanP6 q11EdgeS000G025082P06AtanP5_exact hBridge19
def q11EdgeS000G025082P06AtanSeries : QI := ⟨((4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Rat) / (45045 * 2 ^ 520)), ((4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P06AtanShifted : QI := ⟨((4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Rat) / (45045 * 2 ^ 520)), ((4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P06AtanPositive : QI := ⟨((4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G025082P06AtanValue : QI := ⟨((1692090049473 : Rat) / 1099511627776), ((1692090049475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f9af472397a44250 : q11EdgeS000G025082P06AtanSeries.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c25964f9ef70ede : q11EdgeS000G025082P06AtanSeries.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanSeries_exact : atser q11EdgeS000G025082P06AtanRatio = q11EdgeS000G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P06AtanRatio q11EdgeS000G025082P06AtanDown q11EdgeS000G025082P06AtanUp q11EdgeS000G025082P06AtanH0 q11EdgeS000G025082P06AtanP6 q11EdgeS000G025082P06AtanSeries
    q11EdgeS000G025082P06AtanDown_exact q11EdgeS000G025082P06AtanUp_exact q11EdgeS000G025082P06AtanH0_exact q11EdgeS000G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06AtanDown = N3.frac (35030622337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P06AtanUp = N3.frac (17515311169) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P06AtanH0 = N3.frac (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91070a241a1abe79
  have hBridge7 : q11EdgeS000G025082P06AtanP6 = N3.frac (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20a3b02225ea6f3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35030622337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35030622337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35030622337 : Int) * (8944470224795251065921756180054539384899501010887843306765683719929125675311124804158370552741659127083831106015646629353413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (313330358449343933241401731535286341254906700612161763943741903344426481938434097989144965970395000807662775613927125885726429304986181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) = N3.frac (313330358449343933241401731535286341254906700612161763943741903344426481938434097989144965970395000807662775613927125885726429304986181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35030622337 : Int) * (3414870463498358875298178156328878148847094651589312912411679935119607846178300807613199363729515166251110600790458489948014081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) = N3.frac (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat)) = N3.frac (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((313330358449343933241401731535286341254906700612161763943741903344426481938434097989144965970395000807662775613927125885726429304986181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) - ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat))) = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((313330358449343933241401731535286341254906700612161763943741903344426481938434097989144965970395000807662775613927125885726429304986181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (119625037536587153579862557258499876799154244699517817460011119674895645383014044355880081287097341609056423563107725034444192034669127297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4924311085180742634112995926719529938001521945700014427141779069414511532788781862669298705021638739825863956723519250330050245739979046563976599254319925684233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) + ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat))) = N3.frac (4924311085180742634112995926719529938001521945700014427141779069414511532788781862669298705021638739825863956723519250330050245739979046563976599254319925684233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17515311169 : Int) * 1099511627776 - (35030622337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082P06AtanUp - q11EdgeS000G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4924311085180742634112995926719529938001521945700014427141779069414511532788781862669298705021638739825863956723519250330050245739979046563976599254319925684233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) + ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P06AtanUp - q11EdgeS000G025082P06AtanDown)) = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P06AtanSeries.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9af472397a44250
  have hBridge52 : q11EdgeS000G025082P06AtanSeries.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c25964f9ef70ede
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) - ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat))) = q11EdgeS000G025082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanH0) + ((q11EdgeS000G025082P06AtanDown * q11EdgeS000G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P06AtanUp - q11EdgeS000G025082P06AtanDown)) = q11EdgeS000G025082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7ffe7fb21b9dde0 : q11EdgeS000G025082P06AtanShifted.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b5c59c519ffd475 : q11EdgeS000G025082P06AtanShifted.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanShifted_exact : atanS q11EdgeS000G025082P06AtanReduced = q11EdgeS000G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P06AtanReduced q11EdgeS000G025082P06AtanRatio q11EdgeS000G025082P06AtanIndex q11EdgeS000G025082P06AtanSeries q11EdgeS000G025082P06AtanShifted
    q11EdgeS000G025082P06AtanIndex_exact q11EdgeS000G025082P06AtanRatio_exact q11EdgeS000G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06AtanSeries.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9af472397a44250
  have hBridge5 : q11EdgeS000G025082P06AtanSeries.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c25964f9ef70ede
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P06AtanSeries.lo) = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P06AtanSeries.hi) = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P06AtanShifted.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ffe7fb21b9dde0
  have hBridge17 : q11EdgeS000G025082P06AtanShifted.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5c59c519ffd475
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P06AtanSeries.lo) = q11EdgeS000G025082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P06AtanSeries.hi) = q11EdgeS000G025082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d092b6003efe81bf : q11EdgeS000G025082P06AtanPositive.lo = N3.frac (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca021c5a24ed1a90 : q11EdgeS000G025082P06AtanPositive.hi = N3.frac (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P06AtanPositive_exact : atanP q11EdgeS000G025082P06AtanMagnitude = q11EdgeS000G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P06AtanMagnitude q11EdgeS000G025082P06AtanReduced q11EdgeS000G025082P06AtanShifted q11EdgeS000G025082P06AtanPositive
    q11EdgeS000G025082P06AtanReduced_exact q11EdgeS000G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06AtanMagnitude = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (7029799535693812803249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805828959643812803248 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P06AtanShifted.lo = N3.frac (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ffe7fb21b9dde0
  have hBridge24 : q11EdgeS000G025082P06AtanShifted.hi = N3.frac (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5c59c519ffd475
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4924311085321361797561979796782113985217555121942460030478122694904962258035106732644435047379957928238358952564413654442414007068304500628450140065941766662153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P06AtanShifted.hi) = N3.frac (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4924311085180742633283994416590980963693074423898610280923640153646853057790904803322271882517351412439614993403934672979289230447642512075278348454062873516023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P06AtanShifted.lo) = N3.frac (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P06AtanPositive.lo = N3.frac (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d092b6003efe81bf
  have hBridge46 : q11EdgeS000G025082P06AtanPositive.hi = N3.frac (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca021c5a24ed1a90
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P06AtanShifted.hi) = q11EdgeS000G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P06AtanShifted.lo) = q11EdgeS000G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P06AtanValue_exact : atanI q11EdgeS000G025082P06AtanArgument = q11EdgeS000G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P06AtanArgument q11EdgeS000G025082P06AtanMagnitude q11EdgeS000G025082P06AtanPositive q11EdgeS000G025082P06AtanValue
    q11EdgeS000G025082P06AtanMagnitude_exact q11EdgeS000G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06AtanArgument = N3.frac (7029799535693812803249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (7029799535693812803249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029799535693812803249 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P06AtanPositive.lo = N3.frac (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d092b6003efe81bf
  have hBridge10 : q11EdgeS000G025082P06AtanPositive.hi = N3.frac (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca021c5a24ed1a90
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692090049473 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1207718066929672651708750765767107211005454253436554837032864474095674137335821044280134681548783906505524023803444242006950542748823517670631945612567394240112748749737951232 rfl
  have hInt13 : (4538350815530788011376788629961848574419304166814277232993302721306337352612088593830352418036911256150943325851647079635631391358008116075659605178767007256313999785052249307 : Int) * 1099511627776 < ((1692090049473 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1741279531723961558986131832104876865226518565843642231812632719422132799845150262214203344627623148671709789927074625965253283673364632931111724892701444159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P06AtanPositive.lo) = N3.frac (1692090049473) 1099511627776 := root129_rdn_cert (1692090049473 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692090049475 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1207718100527380151415680636552257149711241560556020007345416314725035626437198898673020143057746782185439472231930882989447920175241965850817978658537858745878453218101428223 rfl
  have hInt17 : (4538350815533470109098862135491110951358178983742766978004331713463233890023962143208169479396373518456553900701623944117280896162375851493576421727791531634088686460332499749 : Int) * 1099511627776 ≤ (1692090049475 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1741279498126254059279201961319726926520731258724177061500080878792771310743772407821317883118660272991794341498587984982755906246946184750925691846730979654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G025082P06AtanPositive.hi) = N3.frac (1692090049475) 1099511627776 := root129_rup_cert (1692090049475 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P06AtanValue.lo = N3.frac (1692090049473) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082P06AtanValue.hi = N3.frac (1692090049475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692090049473 : Int) * 1099511627776 = (1692090049473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P06AtanPositive.lo) = q11EdgeS000G025082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692090049475 : Int) * 1099511627776 = (1692090049475 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P06AtanPositive.hi) = q11EdgeS000G025082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P06 : EV := ⟨⟨((-942811030079 : Rat) / 1099511627776), ((-942811030077 : Rat) / 1099511627776)⟩, ⟨((374763046669 : Rat) / 1099511627776), ((187381523335 : Rat) / 549755813888)⟩, ⟨((1692090049473 : Rat) / 1099511627776), ((1692090049475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082P06AtU_exact : edge q11EdgeS000G025082P06U q11EdgeS000G025082Y = q11EdgeS000G025082P06 := by
  refine q11Edge082_exact q11EdgeS000G025082P06U q11EdgeS000G025082Y q11EdgeS000G025082P06LogArgument q11EdgeS000G025082P06AtanArgument q11EdgeS000G025082P06LogValue q11EdgeS000G025082P06AtanValue q11EdgeS000G025082P06
    q11EdgeS000G025082P06LogArgument_exact q11EdgeS000G025082P06AtanArgument_exact q11EdgeS000G025082P06LogValue_exact q11EdgeS000G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P06U = N3.frac (7029799535693812803249) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (7029799535693812803249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029799535693812803249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P06LogValue.lo = N3.frac (374763046669) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G025082P06LogValue.hi = N3.frac (187381523335) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374763046669 : Int) * (1099511627776 : Int) = (374763046669 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) = N3.frac (374763046669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187381523335 : Int) * (549755813888 : Int) = (187381523335 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) = N3.frac (187381523335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P06AtanValue.lo = N3.frac (1692090049473) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082P06AtanValue.hi = N3.frac (1692090049475) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374763046669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724748581107 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724748581107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7029799535693812803249 : Int) * (-724748581107 : Int) * (5499661630525938855127684218880000 : Int) = (-5094837238960738229953582909616643 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5094837238960738229953582909616643) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1692090049473 : Int) * (8593221297696779461137006592 : Int) = (592153723607720013940078125 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.lo) = N3.frac (592153723607720013940078125) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5094837238960738229953582909616643 : Int) * 8593221297696779461137006592 + (592153723607720013940078125 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-4715858855851797421031932909616643 : Int) * 5499661630525938855127684218880000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.lo)) = N3.frac (-4715858855851797421031932909616643) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187381523335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362374290553 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-362374290553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7029799535693812803249 : Int) * (-362374290553 : Int) * (2749830815262969427563842109440000 : Int) = (-2547418619476854215208944548406697 : Int) * 5001913114507205005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547418619476854215208944548406697) (2749830815262969427563842109440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1692090049475 : Int) * (8593221297696779461137006592 : Int) = (592153723608419921990234375 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.hi) = N3.frac (592153723608419921990234375) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547418619476854215208944548406697 : Int) * 8593221297696779461137006592 + (592153723608419921990234375 : Int) * 2749830815262969427563842109440000) * (2749830815262969427563842109440000 : Int) = (-2357929427922159840172069548406697 : Int) * 2749830815262969427563842109440000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.hi)) = N3.frac (-2357929427922159840172069548406697) (2749830815262969427563842109440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-942811030079 : Int) * 5499661630525938855127684218880000 ≤ (-4715858855851797421031932909616643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2638397117282538343866270620844032 rfl
  have hInt80 : (-4715858855851797421031932909616643 : Int) * 1099511627776 < ((-942811030079 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2861264513243400511261413598035967 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.lo))) = N3.frac (-942811030079) 1099511627776 := root129_rdn_cert (-942811030079 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749830815262969427563842109440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-942811030077 : Int)-1) * 2749830815262969427563842109440000 < (-2357929427922159840172069548406697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2680299161239800209150162006704127 rfl
  have hInt84 : (-2357929427922159840172069548406697 : Int) * 1099511627776 ≤ (-942811030077 : Int) * 2749830815262969427563842109440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69531654023169218413680102735872 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.hi))) = N3.frac (-942811030077) 1099511627776 := root129_rup_cert (-942811030077 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P06.g.lo = N3.frac (-942811030079) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-942811030079 : Int) * 1099511627776 = (-942811030079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.lo))) = q11EdgeS000G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P06.g.hi = N3.frac (-942811030077) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-942811030077 : Int) * 1099511627776 = (-942811030077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P06AtanValue.hi))) = q11EdgeS000G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P06.l.lo = N3.frac (374763046669) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374763046669 : Int) * 1099511627776 = (374763046669 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.lo) = q11EdgeS000G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P06.l.hi = N3.frac (187381523335) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187381523335 : Int) * 549755813888 = (187381523335 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P06LogValue.hi) = q11EdgeS000G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P06.a.lo = N3.frac (1692090049473) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692090049473 : Int) * 1099511627776 = (1692090049473 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082P06AtanValue.lo = q11EdgeS000G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P06.a.hi = N3.frac (1692090049475) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692090049475 : Int) * 1099511627776 = (1692090049475 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082P06AtanValue.hi = q11EdgeS000G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P06_exact : edge (q11EdgeS000G025082X - pinnedEdge 6) q11EdgeS000G025082Y = q11EdgeS000G025082P06 := by
  rw [q11EdgeS000G025082P06U_exact]
  exact q11EdgeS000G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
