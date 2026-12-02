/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082F03U : Rat := ((47448151624956508869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082F03LogArgument : Rat := ((2253793709178530503152940415728475659161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082F03AtanArgument : Rat := ((15816050541652169623 : Rat) / 523515526000000000)
theorem q11EdgeS002G031082F03U_exact : q11EdgeS002G031082X + frequencyEdge 3 = q11EdgeS002G031082F03U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 2 + (7 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (47448151624956508869 : Int) * 8058795039989405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G031082X + frequencyEdge 3) = N3.frac (47448151624956508869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082F03U = N3.frac (47448151624956508869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47448151624956508869 : Int) * 8058795039989405000 = (47448151624956508869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X + frequencyEdge 3) = q11EdgeS002G031082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082F03LogArgument_exact : q11EdgeS002G031082F03U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082F03LogArgument := by
  have hBridge1 : q11EdgeS002G031082F03U = N3.frac (47448151624956508869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47448151624956508869 : Int) * (47448151624956508869 : Int) * (64944177496557835733102512254025000000 : Int) = (2251327092624862993068940415728475659161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082F03U * q11EdgeS002G031082F03U) = N3.frac (2251327092624862993068940415728475659161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03U ^ 2) = (q11EdgeS002G031082F03U * q11EdgeS002G031082F03U) := pow_two q11EdgeS002G031082F03U
  have hBridge8 : (q11EdgeS002G031082F03U ^ 2) = N3.frac (2251327092624862993068940415728475659161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2251327092624862993068940415728475659161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082F03U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082F03LogArgument = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 = (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082F03U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082F03AtanArgument_exact : q11EdgeS002G031082F03U / q11EdgeS002G031082Y = q11EdgeS002G031082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G031082F03U = N3.frac (47448151624956508869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47448151624956508869 : Int) * 1611759007997881 * (523515526000000000 : Int) = (15816050541652169623 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082F03U / q11EdgeS002G031082Y) = N3.frac (15816050541652169623) (523515526000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082F03AtanArgument = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hInt10 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15816050541652169623 : Int) * 523515526000000000 = (15816050541652169623 : Int) * 523515526000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082F03U / q11EdgeS002G031082Y) = q11EdgeS002G031082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082F03LogK : Int := 5
def q11EdgeS002G031082F03LogDown : Rat := ((1192405003311 : Rat) / 1099511627776)
def q11EdgeS002G031082F03LogUp : Rat := ((74525312707 : Rat) / 68719476736)
def q11EdgeS002G031082F03LogY : Rat := ((92893375535 : Rat) / 2291916631087)
theorem q11EdgeS002G031082F03LogK_exact : logRed q11EdgeS002G031082F03LogArgument = q11EdgeS002G031082F03LogK := by
  have hBridge1 : q11EdgeS002G031082F03LogArgument = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27886323448922723703447506309355710441 : Int) * 2253793709178530503152940415728475659161 + (-967754505238455700566195572115202505957 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082F03LogArgument.num = (2253793709178530503152940415728475659161 : Int) ∧ q11EdgeS002G031082F03LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (27886323448922723703447506309355710441) (-967754505238455700566195572115202505957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2253793709178530503152940415728475659161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2253793709178530503152940415728475659161 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2253793709178530503152940415728475659161 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2253793709178530503152940415728475659161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082F03LogArgument / pow2z (5 : Int)) = N3.frac (2253793709178530503152940415728475659161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2078213679889850743459280392128800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078213679889850743459280392128799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2253793709178530503152940415728475659161 : Int) * 3 ≤ (4 : Int) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551473592023811464378300321329773022517 rfl
  have hBridge42 : (q11EdgeS002G031082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2078213679889850743459280392128800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078213679889850743459280392128799999999 rfl
  have hInt45 : (2 : Int) * 2078213679889850743459280392128800000000 ≤ (2253793709178530503152940415728475659161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2604953767755890022540260462927826977483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G031082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2253793709178530503152940415728475659161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G031082F03LogDown_exact : rdn (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK) = q11EdgeS002G031082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogArgument = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253793709178530503152940415728475659161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK) = N3.frac (2253793709178530503152940415728475659161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2078213679889850743459280392128800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192405003311 : Int) * 2078213679889850743459280392128800000000 ≤ (2253793709178530503152940415728475659161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171855443498769208335282500848876455936 rfl
  have hInt18 : (2253793709178530503152940415728475659161 : Int) * 1099511627776 < ((1192405003311 : Int)+1) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1906358236391081535123997891279923544063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK)) = N3.frac (1192405003311) 1099511627776 := root129_rdn_cert (1192405003311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F03LogDown = N3.frac (1192405003311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192405003311 : Int) * 1099511627776 = (1192405003311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK)) = q11EdgeS002G031082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F03LogUp_exact : rup (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK) = q11EdgeS002G031082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogArgument = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2078213679889850743459280392128800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253793709178530503152940415728475659161 : Int) * 1 * (2078213679889850743459280392128800000000 : Int) = (2253793709178530503152940415728475659161 : Int) * 64944177496557835733102512254025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK) = N3.frac (2253793709178530503152940415728475659161) (2078213679889850743459280392128800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2078213679889850743459280392128800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192405003312 : Int)-1) * 2078213679889850743459280392128800000000 < (2253793709178530503152940415728475659161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171855443498769208335282500848876455935 rfl
  have hInt18 : (2253793709178530503152940415728475659161 : Int) * 1099511627776 ≤ (1192405003312 : Int) * 2078213679889850743459280392128800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1906358236391081535123997891279923544064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK)) = N3.frac (1192405003312) 1099511627776 := root129_rup_cert (1192405003312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F03LogUp = N3.frac (74525312707) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192405003312 : Int) * 68719476736 = (74525312707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082F03LogArgument / pow2z q11EdgeS002G031082F03LogK)) = q11EdgeS002G031082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F03LogY_exact : logCoordinate q11EdgeS002G031082F03LogDown = q11EdgeS002G031082F03LogY := by
  have hBridge1 : q11EdgeS002G031082F03LogDown = N3.frac (1192405003311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192405003311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92893375535 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082F03LogDown - (1 : Rat)) = N3.frac (92893375535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192405003311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291916631087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082F03LogDown + (1 : Rat)) = N3.frac (2291916631087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92893375535 : Int) * 1099511627776 * (2291916631087 : Int) = (92893375535 : Int) * 1099511627776 * (2291916631087 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082F03LogDown - (1 : Rat)) / (q11EdgeS002G031082F03LogDown + (1 : Rat))) = N3.frac (92893375535) (2291916631087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082F03LogDown = ((q11EdgeS002G031082F03LogDown - (1 : Rat)) / (q11EdgeS002G031082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082F03LogDown = N3.frac (92893375535) (2291916631087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt23 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92893375535 : Int) * 2291916631087 = (92893375535 : Int) * 2291916631087 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082F03LogDown = q11EdgeS002G031082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082F03LogH0 : Rat := ((2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332 : Rat) / 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357)
def q11EdgeS002G031082F03LogH1 : Rat := ((176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391 : Rat) / 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853)
def q11EdgeS002G031082F03LogH2 : Rat := ((100562504712921157701028985165211692897133097912419316800742031056640574774112 : Rat) / 502222464830642833396235184164109430510932217283199374784158584363132178926185)
def q11EdgeS002G031082F03LogH3 : Rat := ((2735178950565918777506954498383189079630897729054639 : Rat) / 19121787992179318797926886800996820519370694049200373)
def q11EdgeS002G031082F03LogH4 : Rat := ((57859362895349599031643284 : Rat) / 520035302541465181825355331)
def q11EdgeS002G031082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F03LogP1 : Rat := ((8629179218286536536225 : Rat) / 5252881843853183654801569)
def q11EdgeS002G031082F03LogP2 : Rat := ((74462733981308241771263051530691820737250625 : Rat) / 27592767665482422507831005484843896853348764861761)
def q11EdgeS002G031082F03LogP3 : Rat := ((642552276608303774217550301371091522197392650299501669917216390625 : Rat) / 144941548291671813389966864116626098271553309461240800803508970956170903009)
def q11EdgeS002G031082F03LogP4 : Rat := ((5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625 : Rat) / 761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121)
def q11EdgeS002G031082F03LogP5 : Rat := ((47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625 : Rat) / 3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849)
def q11EdgeS002G031082F03LogP6 : Rat := ((412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625 : Rat) / 21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081)
theorem q11EdgeS002G031082F03LogH6_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 6 0 = q11EdgeS002G031082F03LogH6 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082F03LogH5_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 5 1 = q11EdgeS002G031082F03LogH5 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5252881843853183654801569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH6)) = q11EdgeS002G031082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 5 0 q11EdgeS002G031082F03LogH6 q11EdgeS002G031082F03LogH5 q11EdgeS002G031082F03LogH6_exact hBridge32
theorem q11EdgeS002G031082F03LogH4_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 4 2 = q11EdgeS002G031082F03LogH4 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH4 = N3.frac (57859362895349599031643284) (520035302541465181825355331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57781700282385020202817259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (1 : Int) * (57781700282385020202817259 : Int) = (8629179218286536536225 : Int) * 5252881843853183654801569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH5) = N3.frac (8629179218286536536225) (57781700282385020202817259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57781700282385020202817259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520035302541465181825355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57781700282385020202817259 + (8629179218286536536225 : Int) * 9) * (520035302541465181825355331 : Int) = (57859362895349599031643284 : Int) * 9 * 57781700282385020202817259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH5)) = N3.frac (57859362895349599031643284) (520035302541465181825355331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520035302541465181825355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520035302541465181825355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57859362895349599031643284 : Int) * 520035302541465181825355331 = (57859362895349599031643284 : Int) * 520035302541465181825355331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH5)) = q11EdgeS002G031082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 4 1 q11EdgeS002G031082F03LogH5 q11EdgeS002G031082F03LogH4 q11EdgeS002G031082F03LogH5_exact hBridge32
theorem q11EdgeS002G031082F03LogH3_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 3 3 = q11EdgeS002G031082F03LogH3 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH3 = N3.frac (2735178950565918777506954498383189079630897729054639) (19121787992179318797926886800996820519370694049200373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH4 = N3.frac (57859362895349599031643284) (520035302541465181825355331) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520035302541465181825355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2731683998882759828275269542999545788481527721314339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (57859362895349599031643284 : Int) * (2731683998882759828275269542999545788481527721314339 : Int) = (499278811879849890240707911949041592767143962900 : Int) * 5252881843853183654801569 * 520035302541465181825355331 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH4) = N3.frac (499278811879849890240707911949041592767143962900) (2731683998882759828275269542999545788481527721314339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2731683998882759828275269542999545788481527721314339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19121787992179318797926886800996820519370694049200373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2731683998882759828275269542999545788481527721314339 + (499278811879849890240707911949041592767143962900 : Int) * 7) * (19121787992179318797926886800996820519370694049200373 : Int) = (2735178950565918777506954498383189079630897729054639 : Int) * 7 * 2731683998882759828275269542999545788481527721314339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH4)) = N3.frac (2735178950565918777506954498383189079630897729054639) (19121787992179318797926886800996820519370694049200373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19121787992179318797926886800996820519370694049200373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19121787992179318797926886800996820519370694049200373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2735178950565918777506954498383189079630897729054639 : Int) * 19121787992179318797926886800996820519370694049200373 = (2735178950565918777506954498383189079630897729054639 : Int) * 19121787992179318797926886800996820519370694049200373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH4)) = q11EdgeS002G031082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 3 2 q11EdgeS002G031082F03LogH4 q11EdgeS002G031082F03LogH3 q11EdgeS002G031082F03LogH4_exact hBridge32
theorem q11EdgeS002G031082F03LogH2_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 2 4 = q11EdgeS002G031082F03LogH2 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH2 = N3.frac (100562504712921157701028985165211692897133097912419316800742031056640574774112) (502222464830642833396235184164109430510932217283199374784158584363132178926185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH3 = N3.frac (2735178950565918777506954498383189079630897729054639) (19121787992179318797926886800996820519370694049200373) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19121787992179318797926886800996820519370694049200373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100444492966128566679247036832821886102186443456639874956831716872626435785237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (2735178950565918777506954498383189079630897729054639 : Int) * (100444492966128566679247036832821886102186443456639874956831716872626435785237 : Int) = (23602349358518204356389666477961358989330891155888368782062836802827797775 : Int) * 5252881843853183654801569 * 19121787992179318797926886800996820519370694049200373 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH3) = N3.frac (23602349358518204356389666477961358989330891155888368782062836802827797775) (100444492966128566679247036832821886102186443456639874956831716872626435785237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100444492966128566679247036832821886102186443456639874956831716872626435785237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502222464830642833396235184164109430510932217283199374784158584363132178926185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100444492966128566679247036832821886102186443456639874956831716872626435785237 + (23602349358518204356389666477961358989330891155888368782062836802827797775 : Int) * 5) * (502222464830642833396235184164109430510932217283199374784158584363132178926185 : Int) = (100562504712921157701028985165211692897133097912419316800742031056640574774112 : Int) * 5 * 100444492966128566679247036832821886102186443456639874956831716872626435785237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH3)) = N3.frac (100562504712921157701028985165211692897133097912419316800742031056640574774112) (502222464830642833396235184164109430510932217283199374784158584363132178926185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502222464830642833396235184164109430510932217283199374784158584363132178926185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502222464830642833396235184164109430510932217283199374784158584363132178926185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100562504712921157701028985165211692897133097912419316800742031056640574774112 : Int) * 502222464830642833396235184164109430510932217283199374784158584363132178926185 = (100562504712921157701028985165211692897133097912419316800742031056640574774112 : Int) * 502222464830642833396235184164109430510932217283199374784158584363132178926185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH3)) = q11EdgeS002G031082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 2 3 q11EdgeS002G031082F03LogH3 q11EdgeS002G031082F03LogH2 q11EdgeS002G031082F03LogH3_exact hBridge32
theorem q11EdgeS002G031082F03LogH1_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 1 5 = q11EdgeS002G031082F03LogH1 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH1 = N3.frac (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391) (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH2 = N3.frac (100562504712921157701028985165211692897133097912419316800742031056640574774112) (502222464830642833396235184164109430510932217283199374784158584363132178926185) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502222464830642833396235184164109430510932217283199374784158584363132178926185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (100562504712921157701028985165211692897133097912419316800742031056640574774112 : Int) * (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) = (173554375161516228376154128506488973289221161627484181149469958163787799765016696376996632856041440 : Int) * 5252881843853183654801569 * 502222464830642833396235184164109430510932217283199374784158584363132178926185 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH2) = N3.frac (173554375161516228376154128506488973289221161627484181149469958163787799765016696376996632856041440) (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 + (173554375161516228376154128506488973289221161627484181149469958163787799765016696376996632856041440 : Int) * 3) * (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) = (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391 : Int) * 3 * 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH2)) = N3.frac (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391) (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391 : Int) * 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 = (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391 : Int) * 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH2)) = q11EdgeS002G031082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 1 4 q11EdgeS002G031082F03LogH2 q11EdgeS002G031082F03LogH1 q11EdgeS002G031082F03LogH2_exact hBridge32
theorem q11EdgeS002G031082F03LogH0_exact : hsum (q11EdgeS002G031082F03LogY ^ 2) 0 6 = q11EdgeS002G031082F03LogH0 := by
  have hBridge1 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt2 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge6 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge8 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F03LogH0 = N3.frac (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332) (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F03LogH1 = N3.frac (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391) (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853) := rfl
  have hInt19 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8629179218286536536225 : Int) * (176047905514100036737230695870583706932424602300631887710874676204698552017041817454347050773500920391 : Int) * (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) = (1519148927685143800041623950102950675484184374777865139386985575741521033004911985179237383838632318339572794983686612663975 : Int) * 5252881843853183654801569 * 527623053416815561526563625226231653877406143417013210589175618739604292651830402273910162421934636853 := rfl
  have hBridge23 : ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH1) = N3.frac (1519148927685143800041623950102950675484184374777865139386985575741521033004911985179237383838632318339572794983686612663975) (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 + (1519148927685143800041623950102950675484184374777865139386985575741521033004911985179237383838632318339572794983686612663975 : Int) * 1) * (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) = (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332 : Int) * 1 * 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH1)) = N3.frac (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332) (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332 : Int) * 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 = (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332 : Int) * 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F03LogY ^ 2) * q11EdgeS002G031082F03LogH1)) = q11EdgeS002G031082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 0 5 q11EdgeS002G031082F03LogH1 q11EdgeS002G031082F03LogH0 q11EdgeS002G031082F03LogH1_exact hBridge32
theorem q11EdgeS002G031082F03LogP0_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F03LogP0 := by
  have hBridge1 : q11EdgeS002G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082F03LogP1_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F03LogP1 := by
  have hBridge1 : q11EdgeS002G031082F03LogP1 = N3.frac (8629179218286536536225) (5252881843853183654801569) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8629179218286536536225 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 1 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP0 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8629179218286536536225 : Int) * 5252881843853183654801569 = (8629179218286536536225 : Int) * 5252881843853183654801569 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP0 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 0 q11EdgeS002G031082F03LogP0 q11EdgeS002G031082F03LogP1 q11EdgeS002G031082F03LogP0_exact hBridge19
theorem q11EdgeS002G031082F03LogP2_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F03LogP2 := by
  have hBridge1 : q11EdgeS002G031082F03LogP2 = N3.frac (74462733981308241771263051530691820737250625) (27592767665482422507831005484843896853348764861761) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP1 = N3.frac (8629179218286536536225) (5252881843853183654801569) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27592767665482422507831005484843896853348764861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8629179218286536536225 : Int) * (8629179218286536536225 : Int) * (27592767665482422507831005484843896853348764861761 : Int) = (74462733981308241771263051530691820737250625 : Int) * 5252881843853183654801569 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP1 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (74462733981308241771263051530691820737250625) (27592767665482422507831005484843896853348764861761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27592767665482422507831005484843896853348764861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27592767665482422507831005484843896853348764861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74462733981308241771263051530691820737250625 : Int) * 27592767665482422507831005484843896853348764861761 = (74462733981308241771263051530691820737250625 : Int) * 27592767665482422507831005484843896853348764861761 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP1 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 1 q11EdgeS002G031082F03LogP1 q11EdgeS002G031082F03LogP2 q11EdgeS002G031082F03LogP1_exact hBridge19
theorem q11EdgeS002G031082F03LogP3_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F03LogP3 := by
  have hBridge1 : q11EdgeS002G031082F03LogP3 = N3.frac (642552276608303774217550301371091522197392650299501669917216390625) (144941548291671813389966864116626098271553309461240800803508970956170903009) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP2 = N3.frac (74462733981308241771263051530691820737250625) (27592767665482422507831005484843896853348764861761) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (27592767665482422507831005484843896853348764861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144941548291671813389966864116626098271553309461240800803508970956170903009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74462733981308241771263051530691820737250625 : Int) * (8629179218286536536225 : Int) * (144941548291671813389966864116626098271553309461240800803508970956170903009 : Int) = (642552276608303774217550301371091522197392650299501669917216390625 : Int) * 27592767665482422507831005484843896853348764861761 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP2 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (642552276608303774217550301371091522197392650299501669917216390625) (144941548291671813389966864116626098271553309461240800803508970956170903009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144941548291671813389966864116626098271553309461240800803508970956170903009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144941548291671813389966864116626098271553309461240800803508970956170903009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (642552276608303774217550301371091522197392650299501669917216390625 : Int) * 144941548291671813389966864116626098271553309461240800803508970956170903009 = (642552276608303774217550301371091522197392650299501669917216390625 : Int) * 144941548291671813389966864116626098271553309461240800803508970956170903009 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP2 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 2 q11EdgeS002G031082F03LogP2 q11EdgeS002G031082F03LogP3 q11EdgeS002G031082F03LogP2_exact hBridge19
theorem q11EdgeS002G031082F03LogP4_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F03LogP4 := by
  have hBridge1 : q11EdgeS002G031082F03LogP4 = N3.frac (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625) (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP3 = N3.frac (642552276608303774217550301371091522197392650299501669917216390625) (144941548291671813389966864116626098271553309461240800803508970956170903009) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (144941548291671813389966864116626098271553309461240800803508970956170903009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642552276608303774217550301371091522197392650299501669917216390625 : Int) * (8629179218286536536225 : Int) * (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 : Int) = (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625 : Int) * 144941548291671813389966864116626098271553309461240800803508970956170903009 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP3 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625) (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625 : Int) * 761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 = (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625 : Int) * 761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP3 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 3 q11EdgeS002G031082F03LogP3 q11EdgeS002G031082F03LogP4 q11EdgeS002G031082F03LogP3_exact hBridge19
theorem q11EdgeS002G031082F03LogP5_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F03LogP5 := by
  have hBridge1 : q11EdgeS002G031082F03LogP5 = N3.frac (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625) (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP4 = N3.frac (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625) (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5544698751971077158391880725997951192281303784868304876549031375731902498313484062890625 : Int) * (8629179218286536536225 : Int) * (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 : Int) = (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625 : Int) * 761360827441292296575127886329338605883702948653698716578896996738245732542323812805065169440021121 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP4 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625) (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625 : Int) * 3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 = (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625 : Int) * 3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP4 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 4 q11EdgeS002G031082F03LogP4 q11EdgeS002G031082F03LogP5 q11EdgeS002G031082F03LogP4_exact hBridge19
theorem q11EdgeS002G031082F03LogP6_exact : (q11EdgeS002G031082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F03LogP6 := by
  have hBridge1 : q11EdgeS002G031082F03LogP6 = N3.frac (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625) (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081) := rfl
  have hBridge2 : q11EdgeS002G031082F03LogP5 = N3.frac (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625) (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849) := rfl
  have hBridge3 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hInt4 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge8 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge10 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge9.trans hBridge8
  have hInt11 : (3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47846199242168114327070584301064097933402939871413213049948103752609318259830062590766155884623669748525390625 : Int) * (8629179218286536536225 : Int) * (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 : Int) = (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625 : Int) * 3999338467087401066514368828667659201494626632476820480872222051608851577659999447729103160831660871314715639654824423938849 * 5252881843853183654801569 := rfl
  have hBridge15 : (q11EdgeS002G031082F03LogP5 * (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625) (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625 : Int) * 21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 = (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625 : Int) * 21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 := rfl
  have hBridge19 : (q11EdgeS002G031082F03LogP5 * (q11EdgeS002G031082F03LogY ^ 2)) = q11EdgeS002G031082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03LogY ^ 2) 5 q11EdgeS002G031082F03LogP5 q11EdgeS002G031082F03LogP6 q11EdgeS002G031082F03LogP5_exact hBridge19
def q11EdgeS002G031082F03LogPositive : QI := ⟨((3899794103505 : Rat) / 1099511627776), ((3899794103507 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082F03LogPositive_exact : logPos q11EdgeS002G031082F03LogArgument q11EdgeS002G031082F03LogK = q11EdgeS002G031082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082F03LogArgument q11EdgeS002G031082F03LogK q11EdgeS002G031082F03LogDown q11EdgeS002G031082F03LogUp q11EdgeS002G031082F03LogY q11EdgeS002G031082F03LogH0 q11EdgeS002G031082F03LogP6 q11EdgeS002G031082F03LogPositive
    q11EdgeS002G031082F03LogDown_exact q11EdgeS002G031082F03LogUp_exact q11EdgeS002G031082F03LogY_exact q11EdgeS002G031082F03LogH0_exact q11EdgeS002G031082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03LogDown = N3.frac (1192405003311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F03LogUp = N3.frac (74525312707) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G031082F03LogY = N3.frac (92893375535) (2291916631087) := rfl
  have hBridge7 : q11EdgeS002G031082F03LogH0 = N3.frac (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332) (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357) := rfl
  have hBridge8 : q11EdgeS002G031082F03LogP6 = N3.frac (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625) (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192405003311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192405003310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291916631087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291916631086 rfl
  have hInt15 : (0 : Int) * 2291916631087 ≤ (92893375535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92893375535 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92893375535 : Int) * (2773060706619254082894499222216790777311260440681214458383836867340675664351384529261447727840179616139437511075777012402286332 : Int) * (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) = (257598969601334829783900736035149760859299473700389645902521387292055361269228775273872859980030279543892915640027875855005936731073687620 : Int) * 2291916631087 * 2771541557691568939094457598266687826635776256306436593244449881764934143318379617276268490456340983821097938280793325789622357 := rfl
  have hBridge21 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0) = N3.frac (257598969601334829783900736035149760859299473700389645902521387292055361269228775273872859980030279543892915640027875855005936731073687620) (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (257598969601334829783900736035149760859299473700389645902521387292055361269228775273872859980030279543892915640027875855005936731073687620 : Int) * (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) = (515197939202669659567801472070299521718598947400779291805042774584110722538457550547745719960060559087785831280055751710011873462147375240 : Int) * 1 * 6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) = N3.frac (515197939202669659567801472070299521718598947400779291805042774584110722538457550547745719960060559087785831280055751710011873462147375240) (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48148704730866076802937669770854977961655794529643098808927384018583991778838979301167650159667299594913957565061665249071472106645397911865545396155548738216047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92893375535 : Int) * (412873428174514125615787612308277971149551165962043949459205261843554239966153098679708901749226060721009053993972813481152587890625 : Int) * (48148704730866076802937669770854977961655794529643098808927384018583991778838979301167650159667299594913957565061665249071472106645397911865545396155548738216047 : Int) = (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 2291916631087 * 21008052421187032366490296633730532127074232236585939152489359161300757423495398251823912224911386504680704914852744450231830155725777221046485254081 := rfl
  have hBridge31 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) = N3.frac (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375) (48148704730866076802937669770854977961655794529643098808927384018583991778838979301167650159667299594913957565061665249071472106645397911865545396155548738216047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291916631087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92893375535 : Int) * (92893375535 : Int) * (5252881843853183654801569 : Int) = (8629179218286536536225 : Int) * 2291916631087 * 2291916631087 := rfl
  have hBridge36 : (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) = N3.frac (8629179218286536536225) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082F03LogY ^ 2) = (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogY) := pow_two q11EdgeS002G031082F03LogY
  have hBridge38 : (q11EdgeS002G031082F03LogY ^ 2) = N3.frac (8629179218286536536225) (5252881843853183654801569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5252881843853183654801569 - (8629179218286536536225 : Int) * 1) * (5252881843853183654801569 : Int) = (5244252664634897118265344 : Int) * 1 * 5252881843853183654801569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2)) = N3.frac (5244252664634897118265344) (5252881843853183654801569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48148704730866076802937669770854977961655794529643098808927384018583991778838979301167650159667299594913957565061665249071472106645397911865545396155548738216047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5252881843853183654801569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48069608376788134814149496161523089110769988511811595122830672999048345562671209111099042138698670773706612247369604687276591831117415796078506611301575789903872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5244252664634897118265344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 5252881843853183654801569 * (48069608376788134814149496161523089110769988511811595122830672999048345562671209111099042138698670773706612247369604687276591831117415796078506611301575789903872 : Int) = (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 48148704730866076802937669770854977961655794529643098808927384018583991778838979301167650159667299594913957565061665249071472106645397911865545396155548738216047 * (5244252664634897118265344 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))) = N3.frac (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375) (48069608376788134814149496161523089110769988511811595122830672999048345562671209111099042138698670773706612247369604687276591831117415796078506611301575789903872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48069608376788134814149496161523089110769988511811595122830672999048345562671209111099042138698670773706612247369604687276591831117415796078506611301575789903872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * (24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 : Int) = (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 1 * 48069608376788134814149496161523089110769988511811595122830672999048345562671209111099042138698670773706612247369604687276591831117415796078506611301575789903872 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2)))) = N3.frac (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375) (24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G031082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G031082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G031082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74525312707 : Int) * 1099511627776 - (1192405003311 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192405003311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192405003311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192405003311 : Int) = (1 : Int) * 1099511627776 * (1192405003311 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) / q11EdgeS002G031082F03LogDown) = N3.frac (1) (1192405003311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((515197939202669659567801472070299521718598947400779291805042774584110722538457550547745719960060559087785831280055751710011873462147375240 : Int) * 24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 - (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059) * (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) = (450304694246334671979815123077627820207526758998171632662331400363942900690047083404012038412104092956254335187019033395338237908291991500384157373273868514098135 : Int) * 6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 * 24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) = N3.frac (450304694246334671979815123077627820207526758998171632662331400363942900690047083404012038412104092956254335187019033395338237908291991500384157373273868514098135) (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((450304694246334671979815123077627820207526758998171632662331400363942900690047083404012038412104092956254335187019033395338237908291991500384157373273868514098135 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) * (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Int) = (1877995324164283992487862827589528478001294637556383077188206291452672371737850530962537522685503279547458887950146829996157733898047593935823586191821200274823397985477712604711 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogK : Rat) * L2.lo)) = N3.frac (1877995324164283992487862827589528478001294637556383077188206291452672371737850530962537522685503279547458887950146829996157733898047593935823586191821200274823397985477712604711) (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((515197939202669659567801472070299521718598947400779291805042774584110722538457550547745719960060559087785831280055751710011873462147375240 : Int) * 24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 + (38353206411837990186989521794953853763163152106409258153288514551081290432317365484958111694673274854165406916797208189285217991560921630859375 : Int) * 6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059) * (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) = (450304694246334689698996485346779286596685828266852071243707673525020167509340806003568218142726947006901938126072016019756233468602174950154869474419661971129385 : Int) * 6352142189822076935512779947092956414200982222340953194702596916075303335404681043275593701601188038896177959017997291881465706561416412059 * 24034804188394067407074748080761544555384994255905797561415336499524172781335604555549521069349335386853306123684802343638295915558707898039253305650787894951936 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) = N3.frac (450304694246334689698996485346779286596685828266852071243707673525020167509340806003568218142726947006901938126072016019756233468602174950154869474419661971129385) (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192405003311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((450304694246334689698996485346779286596685828266852071243707673525020167509340806003568218142726947006901938126072016019756233468602174950154869474419661971129385 : Int) * 1192405003311 + (1 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) * (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) = (450304694250990859164993736674237128237271873377626965940843766458603420706279708958037393439781638960115495111553481239746134549186275049265579423045763734963241 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 * 1192405003311 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) / q11EdgeS002G031082F03LogDown)) = N3.frac (450304694250990859164993736674237128237271873377626965940843766458603420706279708958037393439781638960115495111553481239746134549186275049265579423045763734963241) (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((450304694250990859164993736674237128237271873377626965940843766458603420706279708958037393439781638960115495111553481239746134549186275049265579423045763734963241 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216) * (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Int) = (1877995324164728041103598722024858340203454180442424233693789294922161633002619831348105738493429473668392502371956305915521086217168976673534887407206847366030944559882110570969 : Int) * 5552039767519029571034266806655916792293933673114239236686942731390083912488524652331939367019696474363113714571189341380446356494061524447067513605332003733897216 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) / q11EdgeS002G031082F03LogDown)) + ((q11EdgeS002G031082F03LogK : Rat) * L2.hi)) = N3.frac (1877995324164728041103598722024858340203454180442424233693789294922161633002619831348105738493429473668392502371956305915521086217168976673534887407206847366030944559882110570969) (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899794103505 : Int) * 529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 ≤ (1877995324164283992487862827589528478001294637556383077188206291452672371737850530962537522685503279547458887950146829996157733898047593935823586191821200274823397985477712604711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487683023024232184323426945513360500679592599408011382148852425086704996392305962710749997527101773697524633250247507164952602746347093875027543053394369336078994974904456052736 rfl
  have hInt114 : (1877995324164283992487862827589528478001294637556383077188206291452672371737850530962537522685503279547458887950146829996157733898047593935823586191821200274823397985477712604711 : Int) * 1099511627776 < ((3899794103505 : Int)+1) * 529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41800749970670385546021411749815157765187146944588642712191765452663052512925956800276324553481462459235936758143810334250731727650167596441145301606317665521005025095543947263 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogK : Rat) * L2.lo))) = N3.frac (3899794103505) 1099511627776 := root129_rdn_cert (3899794103505 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899794103507 : Int)-1) * 529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 < (1877995324164728041103598722024858340203454180442424233693789294922161633002619831348105738493429473668392502371956305915521086217168976673534887407206847366030944559882110570969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446435866328782433154815741648399823318005711038551533905001439125574935535887424860708336222798327299650006682529815663085412341209892483278863539082753813191300548541959634943 rfl
  have hInt118 : (1877995324164728041103598722024858340203454180442424233693789294922161633002619831348105738493429473668392502371956305915521086217168976673534887407206847366030944559882110570969 : Int) * 1099511627776 ≤ (3899794103507 : Int) * 529483772994902569869448357263175658444779746352600024861044190539368048905231919511026322080583236156760570008391317499203334473997261471468688355000687001600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83047906666120136714632615614775835126774035314048490956042751413793113369344494650317985857784908857110563325861501836117922132787368988189824815917933188408699451458040365056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) / q11EdgeS002G031082F03LogDown)) + ((q11EdgeS002G031082F03LogK : Rat) * L2.hi))) = N3.frac (3899794103507) 1099511627776 := root129_rup_cert (3899794103507 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082F03LogPositive.lo = N3.frac (3899794103505) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G031082F03LogPositive.hi = N3.frac (3899794103507) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899794103505 : Int) * 1099511627776 = (3899794103505 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogK : Rat) * L2.lo))) = q11EdgeS002G031082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899794103507 : Int) * 1099511627776 = (3899794103507 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F03LogY * q11EdgeS002G031082F03LogP6) / ((1 : Rat) - (q11EdgeS002G031082F03LogY ^ 2))))) + ((q11EdgeS002G031082F03LogUp - q11EdgeS002G031082F03LogDown) / q11EdgeS002G031082F03LogDown)) + ((q11EdgeS002G031082F03LogK : Rat) * L2.hi))) = q11EdgeS002G031082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082F03LogValue : QI := ⟨((3899794103505 : Rat) / 1099511627776), ((3899794103507 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082F03LogValue_exact : logI q11EdgeS002G031082F03LogArgument = q11EdgeS002G031082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082F03LogArgument q11EdgeS002G031082F03LogK q11EdgeS002G031082F03LogPositive q11EdgeS002G031082F03LogValue q11EdgeS002G031082F03LogK_exact q11EdgeS002G031082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03LogArgument = N3.frac (2253793709178530503152940415728475659161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (2253793709178530503152940415728475659161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253793709178530503152940415728475659160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F03LogPositive.lo = N3.frac (3899794103505) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082F03LogPositive.hi = N3.frac (3899794103507) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082F03LogValue.lo = N3.frac (3899794103505) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082F03LogValue.hi = N3.frac (3899794103507) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3899794103505 : Int) * 1099511627776 = (3899794103505 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082F03LogPositive.lo = q11EdgeS002G031082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3899794103507 : Int) * 1099511627776 = (3899794103507 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082F03LogPositive.hi = q11EdgeS002G031082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082F03AtanMagnitude : Rat := ((15816050541652169623 : Rat) / 523515526000000000)
def q11EdgeS002G031082F03AtanReduced : Rat := ((523515526000000000 : Rat) / 15816050541652169623)
def q11EdgeS002G031082F03AtanRatio : Rat := ((523515526000000000 : Rat) / 15816050541652169623)
def q11EdgeS002G031082F03AtanDown : Rat := ((36394130547 : Rat) / 1099511627776)
def q11EdgeS002G031082F03AtanUp : Rat := ((9098532637 : Rat) / 274877906944)
def q11EdgeS002G031082F03AtanIndex : Nat := 0
theorem q11EdgeS002G031082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082F03AtanArgument = q11EdgeS002G031082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082F03AtanArgument = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (0 : Int) * 523515526000000000 ≤ (15816050541652169623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15816050541652169623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082F03AtanMagnitude = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15816050541652169623 : Int) * 523515526000000000 = (15816050541652169623 : Int) * 523515526000000000 := rfl
  have hBridge11 : q11EdgeS002G031082F03AtanArgument = q11EdgeS002G031082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082F03AtanMagnitude = q11EdgeS002G031082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G031082F03AtanMagnitude = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (1 : Int) * 523515526000000000 < (15816050541652169623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292535015652169622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 523515526000000000 * (15816050541652169623 : Int) = (523515526000000000 : Int) * 1 * (15816050541652169623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082F03AtanMagnitude) = N3.frac (523515526000000000) (15816050541652169623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082F03AtanReduced = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hInt14 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523515526000000000 : Int) * 15816050541652169623 = (523515526000000000 : Int) * 15816050541652169623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082F03AtanMagnitude) = q11EdgeS002G031082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082F03AtanIndex_exact : atIdx q11EdgeS002G031082F03AtanReduced = q11EdgeS002G031082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G031082F03AtanReduced = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15816050541652169623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15816050541652169622 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (523515526000000000 : Int) * 8 < (1 : Int) * 15816050541652169623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11627926333652169622 rfl
  have hBridge13 : q11EdgeS002G031082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082F03AtanIndex]
theorem q11EdgeS002G031082F03AtanRatio_exact : (q11EdgeS002G031082F03AtanReduced - (q11EdgeS002G031082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082F03AtanReduced * ((q11EdgeS002G031082F03AtanIndex : Rat) / 4)) = q11EdgeS002G031082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G031082F03AtanReduced = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((523515526000000000 : Int) * 1 - (0 : Int) * 15816050541652169623) * (15816050541652169623 : Int) = (523515526000000000 : Int) * 15816050541652169623 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082F03AtanReduced - ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (523515526000000000) (15816050541652169623) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523515526000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15816050541652169623 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082F03AtanReduced * ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082F03AtanReduced * ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (523515526000000000 : Int) * 1 * (15816050541652169623 : Int) = (523515526000000000 : Int) * 15816050541652169623 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F03AtanReduced - ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F03AtanReduced * ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (523515526000000000) (15816050541652169623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082F03AtanRatio = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hInt35 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15816050541652169623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (523515526000000000 : Int) * 15816050541652169623 = (523515526000000000 : Int) * 15816050541652169623 := rfl
  have hBridge38 : ((q11EdgeS002G031082F03AtanReduced - ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F03AtanReduced * ((q11EdgeS002G031082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082F03AtanDown_exact : rdn q11EdgeS002G031082F03AtanRatio = q11EdgeS002G031082F03AtanDown := by
  have hBridge1 : q11EdgeS002G031082F03AtanRatio = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hInt2 : 0 < (15816050541652169623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36394130547 : Int) * 15816050541652169623 ≤ (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7429727850750226219 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 < ((36394130547 : Int)+1) * 15816050541652169623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8386322690901943403 rfl
  have hBridge5 : (rdn q11EdgeS002G031082F03AtanRatio) = N3.frac (36394130547) 1099511627776 := root129_rdn_cert (36394130547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36394130547 : Int) * 1099511627776 = (36394130547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082F03AtanRatio) = q11EdgeS002G031082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082F03AtanUp_exact : rup q11EdgeS002G031082F03AtanRatio = q11EdgeS002G031082F03AtanUp := by
  have hBridge1 : q11EdgeS002G031082F03AtanRatio = N3.frac (523515526000000000) (15816050541652169623) := rfl
  have hInt2 : 0 < (15816050541652169623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36394130548 : Int)-1) * 15816050541652169623 < (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7429727850750226218 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 ≤ (36394130548 : Int) * 15816050541652169623 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8386322690901943404 rfl
  have hBridge5 : (rup q11EdgeS002G031082F03AtanRatio) = N3.frac (36394130548) 1099511627776 := root129_rup_cert (36394130548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F03AtanUp = N3.frac (9098532637) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36394130548 : Int) * 274877906944 = (9098532637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082F03AtanRatio) = q11EdgeS002G031082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082F03AtanH0 : Rat := ((993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G031082F03AtanH1 : Rat := ((821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G031082F03AtanH2 : Rat := ((135940845262895231338955426594040932349077354674842526674001157752242155957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G031082F03AtanH3 : Rat := ((16062830606835522872431546268211793048114030319351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G031082F03AtanH4 : Rat := ((13286263221116472215095055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G031082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F03AtanP1 : Rat := ((1324532738272078519209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082F03AtanP2 : Rat := ((1754386974754530456071791449098962181985681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082F03AtanP3 : Rat := ((2323742983660486113095928565392140452330662259497933661721446329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082F03AtanP4 : Rat := ((3077873657188353483806576463427512183644827862603138618692772985946905045032089033761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082F03AtanP5 : Rat := ((4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082F03AtanP6 : Rat := ((5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082F03AtanH6_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 6 0 = q11EdgeS002G031082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082F03AtanH5_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 5 1 = q11EdgeS002G031082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1324532738272078519209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH6)) = q11EdgeS002G031082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 5 0 q11EdgeS002G031082F03AtanH6 q11EdgeS002G031082F03AtanH5 q11EdgeS002G031082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad14e0d71a16cc3c : q11EdgeS002G031082F03AtanH4 = N3.frac (13286263221116472215095055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanH4_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 4 2 = q11EdgeS002G031082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH4 = N3.frac (13286263221116472215095055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad14e0d71a16cc3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1324532738272078519209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1324532738272078519209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH5) = N3.frac (-1324532738272078519209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1324532738272078519209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286263221116472215095055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH5)) = N3.frac (13286263221116472215095055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286263221116472215095055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286263221116472215095055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH5)) = q11EdgeS002G031082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 4 1 q11EdgeS002G031082F03AtanH5 q11EdgeS002G031082F03AtanH4 q11EdgeS002G031082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_989cdf9a74f38776 : q11EdgeS002G031082F03AtanH3 = N3.frac (16062830606835522872431546268211793048114030319351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanH3_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 3 3 = q11EdgeS002G031082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH3 = N3.frac (16062830606835522872431546268211793048114030319351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_989cdf9a74f38776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH4 = N3.frac (13286263221116472215095055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad14e0d71a16cc3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1324532738272078519209 : Int) * (13286263221116472215095055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1955343400629889686998127381045738300175379055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH4) = N3.frac (-1955343400629889686998127381045738300175379055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1955343400629889686998127381045738300175379055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062830606835522872431546268211793048114030319351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH4)) = N3.frac (16062830606835522872431546268211793048114030319351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062830606835522872431546268211793048114030319351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062830606835522872431546268211793048114030319351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH4)) = q11EdgeS002G031082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 3 2 q11EdgeS002G031082F03AtanH4 q11EdgeS002G031082F03AtanH3 q11EdgeS002G031082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50918ad3fe6bb2ab : q11EdgeS002G031082F03AtanH2 = N3.frac (135940845262895231338955426594040932349077354674842526674001157752242155957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanH2_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 2 4 = q11EdgeS002G031082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH2 = N3.frac (135940845262895231338955426594040932349077354674842526674001157752242155957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50918ad3fe6bb2ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH3 = N3.frac (16062830606835522872431546268211793048114030319351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_989cdf9a74f38776
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1324532738272078519209 : Int) * (16062830606835522872431546268211793048114030319351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21275745008072407791696192632758673927781076916026620272503949457913359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH3) = N3.frac (-21275745008072407791696192632758673927781076916026620272503949457913359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21275745008072407791696192632758673927781076916026620272503949457913359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135940845262895231338955426594040932349077354674842526674001157752242155957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH3)) = N3.frac (135940845262895231338955426594040932349077354674842526674001157752242155957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135940845262895231338955426594040932349077354674842526674001157752242155957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135940845262895231338955426594040932349077354674842526674001157752242155957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH3)) = q11EdgeS002G031082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 2 3 q11EdgeS002G031082F03AtanH3 q11EdgeS002G031082F03AtanH2 q11EdgeS002G031082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8dca256edbc329ed : q11EdgeS002G031082F03AtanH1 = N3.frac (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanH1_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 1 5 = q11EdgeS002G031082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH1 = N3.frac (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dca256edbc329ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH2 = N3.frac (135940845262895231338955426594040932349077354674842526674001157752242155957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50918ad3fe6bb2ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1324532738272078519209 : Int) * (135940845262895231338955426594040932349077354674842526674001157752242155957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-180058100019083534451678374101373533432957755618336984111678835235469547349129876958366198278013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH2) = N3.frac (-180058100019083534451678374101373533432957755618336984111678835235469547349129876958366198278013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-180058100019083534451678374101373533432957755618336984111678835235469547349129876958366198278013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH2)) = N3.frac (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH2)) = q11EdgeS002G031082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 1 4 q11EdgeS002G031082F03AtanH2 q11EdgeS002G031082F03AtanH1 q11EdgeS002G031082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd1ac2c334afce8c : q11EdgeS002G031082F03AtanH0 = N3.frac (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanH0_exact : hsum (-q11EdgeS002G031082F03AtanDown ^ 2) 0 6 = q11EdgeS002G031082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge8 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (-1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F03AtanH0 = N3.frac (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd1ac2c334afce8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F03AtanH1 = N3.frac (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dca256edbc329ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1324532738272078519209 : Int) * (821814834529493131118728321752973443521742367840456305477275982505848185783499222127965304875747721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-362840217710654880651885360147243784712953499537473331633603162882411801282454221158852555153019681584037255222112157563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH1) = N3.frac (-362840217710654880651885360147243784712953499537473331633603162882411801282454221158852555153019681584037255222112157563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-362840217710654880651885360147243784712953499537473331633603162882411801282454221158852555153019681584037255222112157563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH1)) = N3.frac (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F03AtanDown ^ 2)) * q11EdgeS002G031082F03AtanH1)) = q11EdgeS002G031082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F03AtanDown ^ 2) 0 5 q11EdgeS002G031082F03AtanH1 q11EdgeS002G031082F03AtanH0 q11EdgeS002G031082F03AtanH1_exact hBridge33
theorem q11EdgeS002G031082F03AtanP0_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6eb05f2e3eb6d55e : q11EdgeS002G031082F03AtanP1 = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP1_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP1 = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb05f2e3eb6d55e
  have hBridge2 : q11EdgeS002G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP0 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1324532738272078519209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1324532738272078519209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP0 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 0 q11EdgeS002G031082F03AtanP0 q11EdgeS002G031082F03AtanP1 q11EdgeS002G031082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e89ed30e8330fff9 : q11EdgeS002G031082F03AtanP2 = N3.frac (1754386974754530456071791449098962181985681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP2_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP2 = N3.frac (1754386974754530456071791449098962181985681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e89ed30e8330fff9
  have hBridge2 : q11EdgeS002G031082F03AtanP1 = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb05f2e3eb6d55e
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1324532738272078519209 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1754386974754530456071791449098962181985681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP1 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (1754386974754530456071791449098962181985681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1754386974754530456071791449098962181985681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1754386974754530456071791449098962181985681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP1 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 1 q11EdgeS002G031082F03AtanP1 q11EdgeS002G031082F03AtanP2 q11EdgeS002G031082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_162592db807b9df3 : q11EdgeS002G031082F03AtanP3 = N3.frac (2323742983660486113095928565392140452330662259497933661721446329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP3_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP3 = N3.frac (2323742983660486113095928565392140452330662259497933661721446329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_162592db807b9df3
  have hBridge2 : q11EdgeS002G031082F03AtanP2 = N3.frac (1754386974754530456071791449098962181985681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e89ed30e8330fff9
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1754386974754530456071791449098962181985681 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2323742983660486113095928565392140452330662259497933661721446329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP2 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (2323742983660486113095928565392140452330662259497933661721446329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2323742983660486113095928565392140452330662259497933661721446329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2323742983660486113095928565392140452330662259497933661721446329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP2 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 2 q11EdgeS002G031082F03AtanP2 q11EdgeS002G031082F03AtanP3 q11EdgeS002G031082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afd383b3087c55f0 : q11EdgeS002G031082F03AtanP4 = N3.frac (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP4_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP4 = N3.frac (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afd383b3087c55f0
  have hBridge2 : q11EdgeS002G031082F03AtanP3 = N3.frac (2323742983660486113095928565392140452330662259497933661721446329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_162592db807b9df3
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2323742983660486113095928565392140452330662259497933661721446329 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP3 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP3 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 3 q11EdgeS002G031082F03AtanP3 q11EdgeS002G031082F03AtanP4 q11EdgeS002G031082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7dc9f6d0a5a4cb47 : q11EdgeS002G031082F03AtanP5 = N3.frac (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP5_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP5 = N3.frac (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7dc9f6d0a5a4cb47
  have hBridge2 : q11EdgeS002G031082F03AtanP4 = N3.frac (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afd383b3087c55f0
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3077873657188353483806576463427512183644827862603138618692772985946905045032089033761 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP4 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP4 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 4 q11EdgeS002G031082F03AtanP4 q11EdgeS002G031082F03AtanP5 q11EdgeS002G031082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15ce7d66907b9b5c : q11EdgeS002G031082F03AtanP6 = N3.frac (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanP6_exact : (q11EdgeS002G031082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G031082F03AtanP6 = N3.frac (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15ce7d66907b9b5c
  have hBridge2 : q11EdgeS002G031082F03AtanP5 = N3.frac (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7dc9f6d0a5a4cb47
  have hBridge3 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36394130547 : Int) * (36394130547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324532738272078519209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F03AtanDown ^ 2) = (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanDown) := pow_two q11EdgeS002G031082F03AtanDown
  have hBridge10 : (q11EdgeS002G031082F03AtanDown ^ 2) = N3.frac (1324532738272078519209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4076744423211186528578359899784949261876632328029313835259443047298381023248797477096094013811540488015049 : Int) * (1324532738272078519209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F03AtanP5 * (q11EdgeS002G031082F03AtanDown ^ 2)) = N3.frac (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F03AtanP5 * (q11EdgeS002G031082F03AtanDown ^ 2)) = q11EdgeS002G031082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F03AtanDown ^ 2) 5 q11EdgeS002G031082F03AtanP5 q11EdgeS002G031082F03AtanP6 q11EdgeS002G031082F03AtanP5_exact hBridge19
def q11EdgeS002G031082F03AtanSeries : QI := ⟨((568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Rat) / (5005 * 2 ^ 520)), ((568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G031082F03AtanShifted : QI := ⟨((568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Rat) / (5005 * 2 ^ 520)), ((568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G031082F03AtanPositive : QI := ⟨((503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G031082F03AtanValue : QI := ⟨((1690727978373 : Rat) / 1099511627776), ((1690727978375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a059089455f95507 : q11EdgeS002G031082F03AtanSeries.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e90a734a498a3fe7 : q11EdgeS002G031082F03AtanSeries.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanSeries_exact : atser q11EdgeS002G031082F03AtanRatio = q11EdgeS002G031082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082F03AtanRatio q11EdgeS002G031082F03AtanDown q11EdgeS002G031082F03AtanUp q11EdgeS002G031082F03AtanH0 q11EdgeS002G031082F03AtanP6 q11EdgeS002G031082F03AtanSeries
    q11EdgeS002G031082F03AtanDown_exact q11EdgeS002G031082F03AtanUp_exact q11EdgeS002G031082F03AtanH0_exact q11EdgeS002G031082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03AtanDown = N3.frac (36394130547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F03AtanUp = N3.frac (9098532637) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082F03AtanH0 = N3.frac (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd1ac2c334afce8c
  have hBridge7 : q11EdgeS002G031082F03AtanP6 = N3.frac (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15ce7d66907b9b5c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36394130547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36394130547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36394130547 : Int) * (993803362845749152136876995861012327832223776739713579108170249105266922675201405711254608457700045421238683954285672792197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (36168609325455804066884065400246861326702313643982518037451359880238594329122234438973311607364905780428390270278746955730943620941759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) = N3.frac (36168609325455804066884065400246861326702313643982518037451359880238594329122234438973311607364905780428390270278746955730943620941759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36394130547 : Int) * (5399781454111338230787458724991053778479889468380572878727425093234913956333985434334180713177449891264122167148445743627576241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) = N3.frac (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat)) = N3.frac (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36168609325455804066884065400246861326702313643982518037451359880238594329122234438973311607364905780428390270278746955730943620941759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) - ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat))) = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36168609325455804066884065400246861326702313643982518037451359880238594329122234438973311607364905780428390270278746955730943620941759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196520351166197533444150787447698582621094716526372998027053508072355105065131323429954668899669674519217417008557089121728503064149533827 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (568427153750273713813532903765467378511188511391875766231285615000582781179852176983871411686956944832465865447617182043480151378546174571221891303307607369987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) + ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat))) = N3.frac (568427153750273713813532903765467378511188511391875766231285615000582781179852176983871411686956944832465865447617182043480151378546174571221891303307607369987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9098532637 : Int) * 1099511627776 - (36394130547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082F03AtanUp - q11EdgeS002G031082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((568427153750273713813532903765467378511188511391875766231285615000582781179852176983871411686956944832465865447617182043480151378546174571221891303307607369987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) + ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F03AtanUp - q11EdgeS002G031082F03AtanDown)) = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082F03AtanSeries.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a059089455f95507
  have hBridge52 : q11EdgeS002G031082F03AtanSeries.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90a734a498a3fe7
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) - ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat))) = q11EdgeS002G031082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanH0) + ((q11EdgeS002G031082F03AtanDown * q11EdgeS002G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F03AtanUp - q11EdgeS002G031082F03AtanDown)) = q11EdgeS002G031082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0cd5d6c978b57b4a : q11EdgeS002G031082F03AtanShifted.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f911efb72559c2e : q11EdgeS002G031082F03AtanShifted.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanShifted_exact : atanS q11EdgeS002G031082F03AtanReduced = q11EdgeS002G031082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082F03AtanReduced q11EdgeS002G031082F03AtanRatio q11EdgeS002G031082F03AtanIndex q11EdgeS002G031082F03AtanSeries q11EdgeS002G031082F03AtanShifted
    q11EdgeS002G031082F03AtanIndex_exact q11EdgeS002G031082F03AtanRatio_exact q11EdgeS002G031082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03AtanSeries.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a059089455f95507
  have hBridge5 : q11EdgeS002G031082F03AtanSeries.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90a734a498a3fe7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082F03AtanSeries.lo) = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082F03AtanSeries.hi) = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082F03AtanShifted.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cd5d6c978b57b4a
  have hBridge17 : q11EdgeS002G031082F03AtanShifted.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f911efb72559c2e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082F03AtanSeries.lo) = q11EdgeS002G031082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082F03AtanSeries.hi) = q11EdgeS002G031082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f7ad7f79ea3e5a3a : q11EdgeS002G031082F03AtanPositive.lo = N3.frac (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9cabf412f6630e8 : q11EdgeS002G031082F03AtanPositive.hi = N3.frac (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F03AtanPositive_exact : atanP q11EdgeS002G031082F03AtanMagnitude = q11EdgeS002G031082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082F03AtanMagnitude q11EdgeS002G031082F03AtanReduced q11EdgeS002G031082F03AtanShifted q11EdgeS002G031082F03AtanPositive
    q11EdgeS002G031082F03AtanReduced_exact q11EdgeS002G031082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03AtanMagnitude = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (1 : Int) * 523515526000000000 < (15816050541652169623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292535015652169622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082F03AtanShifted.lo = N3.frac (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cd5d6c978b57b4a
  have hBridge24 : q11EdgeS002G031082F03AtanShifted.hi = N3.frac (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f911efb72559c2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (568427153765898065307864444883532272646303308752147499935323795610632861762777162536664338615659076878298642763272115833742791526137891689496729171265589700867 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F03AtanShifted.hi) = N3.frac (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (568427153750273713662212233367495277759192405057147857613042683275275572699020975768157980786805825791400770394871532663682740281957215947490943943912466323197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F03AtanShifted.lo) = N3.frac (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082F03AtanPositive.lo = N3.frac (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7ad7f79ea3e5a3a
  have hBridge46 : q11EdgeS002G031082F03AtanPositive.hi = N3.frac (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9cabf412f6630e8
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F03AtanShifted.hi) = q11EdgeS002G031082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F03AtanShifted.lo) = q11EdgeS002G031082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082F03AtanValue_exact : atanI q11EdgeS002G031082F03AtanArgument = q11EdgeS002G031082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082F03AtanArgument q11EdgeS002G031082F03AtanMagnitude q11EdgeS002G031082F03AtanPositive q11EdgeS002G031082F03AtanValue
    q11EdgeS002G031082F03AtanMagnitude_exact q11EdgeS002G031082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03AtanArgument = N3.frac (15816050541652169623) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (0 : Int) * 523515526000000000 ≤ (15816050541652169623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15816050541652169623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F03AtanPositive.lo = N3.frac (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7ad7f79ea3e5a3a
  have hBridge10 : q11EdgeS002G031082F03AtanPositive.hi = N3.frac (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9cabf412f6630e8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690727978373 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293379794334313937277787591211767887221638424555055712554355252688882610277806830345577525448679003207661246715376692075892973060936761169051383222968416248901416527748661248 rfl
  have hInt13 : (503855289753233290143887361982926453632599808680736776403256476188733771207171085650183861742258366696718530888251832370205603651605816717212511455792514227536912349977593673 : Int) * 1099511627776 < ((1690727978373 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34286605516089863910532697440674787915247444253855072872922213257540382742301092598237810793144002923142510365792071032129674319306366675586802388728121351098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G031082F03AtanPositive.lo) = N3.frac (1690727978373) 1099511627776 := root129_rdn_cert (1690727978373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690727978375 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293379799309103486277363293251608889619978590992136446258357301382346294470945128037578464716500356124215586799614027453892017025015388064173689184024846527319828135344603135 rfl
  have hInt17 : (503855289753531301003024858783128274939702430473406179001701699453969679677302090189703466747734677854690511934397787137227039796252777547485095876992304760285608343954045111 : Int) * 1099511627776 ≤ (1690727978375 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34286600541300314910956995400833785516907277816774339168920164564076698549162794906236871525322650006588170281554735654130630355227739780464496427671691072680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G031082F03AtanPositive.hi) = N3.frac (1690727978375) 1099511627776 := root129_rup_cert (1690727978375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082F03AtanValue.lo = N3.frac (1690727978373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082F03AtanValue.hi = N3.frac (1690727978375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690727978373 : Int) * 1099511627776 = (1690727978373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082F03AtanPositive.lo) = q11EdgeS002G031082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690727978375 : Int) * 1099511627776 = (1690727978375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082F03AtanPositive.hi) = q11EdgeS002G031082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082F03 : EV := ⟨⟨((2668177026705 : Rat) / 549755813888), ((5336354053417 : Rat) / 1099511627776)⟩, ⟨((3899794103505 : Rat) / 2199023255552), ((3899794103507 : Rat) / 2199023255552)⟩, ⟨((1690727978373 : Rat) / 1099511627776), ((1690727978375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082F03AtU_exact : edge q11EdgeS002G031082F03U q11EdgeS002G031082Y = q11EdgeS002G031082F03 := by
  refine q11Edge082_exact q11EdgeS002G031082F03U q11EdgeS002G031082Y q11EdgeS002G031082F03LogArgument q11EdgeS002G031082F03AtanArgument q11EdgeS002G031082F03LogValue q11EdgeS002G031082F03AtanValue q11EdgeS002G031082F03
    q11EdgeS002G031082F03LogArgument_exact q11EdgeS002G031082F03AtanArgument_exact q11EdgeS002G031082F03LogValue_exact q11EdgeS002G031082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F03U = N3.frac (47448151624956508869) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (47448151624956508869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47448151624956508869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082F03LogValue.lo = N3.frac (3899794103505) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082F03LogValue.hi = N3.frac (3899794103507) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3899794103505 : Int) * (2199023255552 : Int) = (3899794103505 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) = N3.frac (3899794103505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3899794103507 : Int) * (2199023255552 : Int) = (3899794103507 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) = N3.frac (3899794103507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082F03AtanValue.lo = N3.frac (1690727978373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082F03AtanValue.hi = N3.frac (1690727978375) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3899794103505 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700770847953 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) - (1 : Rat)) = N3.frac (1700770847953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47448151624956508869 : Int) * (1700770847953 : Int) * (17721477704663811410687426560000 : Int) = (80698433072979796425875694995157 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) - (1 : Rat))) = N3.frac (80698433072979796425875694995157) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1690727978373 : Int) * (13844904456768602664599552 : Int) = (4149011001191520558740625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.lo) = N3.frac (4149011001191520558740625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((80698433072979796425875694995157 : Int) * 13844904456768602664599552 + (4149011001191520558740625 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (86009167154504942741063694995157 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.lo)) = N3.frac (86009167154504942741063694995157) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3899794103507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700770847955 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) - (1 : Rat)) = N3.frac (1700770847955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47448151624956508869 : Int) * (1700770847955 : Int) * (3544295540932762282137485312000 : Int) = (16139686614614938545825121602579 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) - (1 : Rat))) = N3.frac (16139686614614938545825121602579) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1690727978375 : Int) * (13844904456768602664599552 : Int) = (4149011001196428516796875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.hi) = N3.frac (4149011001196428516796875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16139686614614938545825121602579 : Int) * 13844904456768602664599552 + (4149011001196428516796875 : Int) * 3544295540932762282137485312000) * (3544295540932762282137485312000 : Int) = (17201833430921224246125121602579 : Int) * 3544295540932762282137485312000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.hi)) = N3.frac (17201833430921224246125121602579) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5336354053410 : Int) * 17721477704663811410687426560000 ≤ (86009167154504942741063694995157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10130801902959643844564937080832 rfl
  have hInt80 : (86009167154504942741063694995157 : Int) * 1099511627776 < ((5336354053410 : Int)+1) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7590675801704167566122489479167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.lo))) = N3.frac (5336354053410) 1099511627776 := root129_rdn_cert (5336354053410 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3544295540932762282137485312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5336354053417 : Int)-1) * 3544295540932762282137485312000 < (17201833430921224246125121602579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3009772285822556529214623842303 rfl
  have hInt84 : (17201833430921224246125121602579 : Int) * 1099511627776 ≤ (5336354053417 : Int) * 3544295540932762282137485312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534523255110205752922861469696 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.hi))) = N3.frac (5336354053417) 1099511627776 := root129_rup_cert (5336354053417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082F03.g.lo = N3.frac (2668177026705) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5336354053410 : Int) * 549755813888 = (2668177026705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.lo))) = q11EdgeS002G031082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082F03.g.hi = N3.frac (5336354053417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5336354053417 : Int) * 1099511627776 = (5336354053417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F03AtanValue.hi))) = q11EdgeS002G031082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082F03.l.lo = N3.frac (3899794103505) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3899794103505 : Int) * 2199023255552 = (3899794103505 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.lo) = q11EdgeS002G031082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082F03.l.hi = N3.frac (3899794103507) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3899794103507 : Int) * 2199023255552 = (3899794103507 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F03LogValue.hi) = q11EdgeS002G031082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082F03.a.lo = N3.frac (1690727978373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690727978373 : Int) * 1099511627776 = (1690727978373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082F03AtanValue.lo = q11EdgeS002G031082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082F03.a.hi = N3.frac (1690727978375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690727978375 : Int) * 1099511627776 = (1690727978375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082F03AtanValue.hi = q11EdgeS002G031082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082F03_exact : edge (q11EdgeS002G031082X + frequencyEdge 3) q11EdgeS002G031082Y = q11EdgeS002G031082F03 := by
  rw [q11EdgeS002G031082F03U_exact]
  exact q11EdgeS002G031082F03AtU_exact

end Li2Lean.P0.Q11Data
end
