/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082F03U : Rat := ((7401484881220219976469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082F03LogArgument : Rat := ((54818150966786020792408080368414006913707961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082F03AtanArgument : Rat := ((2467161627073406658823 : Rat) / 63396915325000000000)
theorem q11EdgeS002G006082F03U_exact : q11EdgeS002G006082X + frequencyEdge 3 = q11EdgeS002G006082F03U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 2 + (7 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (7401484881220219976469 : Int) * 1255518204436151405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G006082X + frequencyEdge 3) = N3.frac (7401484881220219976469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082F03U = N3.frac (7401484881220219976469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7401484881220219976469 : Int) * 1255518204436151405000 = (7401484881220219976469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X + frequencyEdge 3) = q11EdgeS002G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082F03LogArgument_exact : q11EdgeS002G006082F03U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082F03LogArgument := by
  have hBridge1 : q11EdgeS002G006082F03U = N3.frac (7401484881220219976469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7401484881220219976469 : Int) * (7401484881220219976469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (54781978446931493813707455368414006913707961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082F03U * q11EdgeS002G006082F03U) = N3.frac (54781978446931493813707455368414006913707961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03U ^ 2) = (q11EdgeS002G006082F03U * q11EdgeS002G006082F03U) := pow_two q11EdgeS002G006082F03U
  have hBridge8 : (q11EdgeS002G006082F03U ^ 2) = N3.frac (54781978446931493813707455368414006913707961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54781978446931493813707455368414006913707961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082F03U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082F03LogArgument = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 = (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082F03U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082F03AtanArgument_exact : q11EdgeS002G006082F03U / q11EdgeS002G006082Y = q11EdgeS002G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G006082F03U = N3.frac (7401484881220219976469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7401484881220219976469 : Int) * 251103640887230281 * (63396915325000000000 : Int) = (2467161627073406658823 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082F03U / q11EdgeS002G006082Y) = N3.frac (2467161627073406658823) (63396915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082F03AtanArgument = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hInt10 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2467161627073406658823 : Int) * 63396915325000000000 = (2467161627073406658823 : Int) * 63396915325000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082F03U / q11EdgeS002G006082Y) = q11EdgeS002G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082F03LogK : Int := 5
def q11EdgeS002G006082F03LogDown : Rat := ((1194890759167 : Rat) / 1099511627776)
def q11EdgeS002G006082F03LogUp : Rat := ((1166885507 : Rat) / 1073741824)
def q11EdgeS002G006082F03LogY : Rat := ((95379131391 : Rat) / 2294402386943)
theorem q11EdgeS002G006082F03LogK_exact : logRed q11EdgeS002G006082F03LogArgument = q11EdgeS002G006082F03LogK := by
  have hBridge1 : q11EdgeS002G006082F03LogArgument = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-757219817202670571200766666593855971722359 : Int) * 54818150966786020792408080368414006913707961 + (26332999178968535927248743028012136052528652 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082F03LogArgument.num = (54818150966786020792408080368414006913707961 : Int) ∧ q11EdgeS002G006082F03LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-757219817202670571200766666593855971722359) (26332999178968535927248743028012136052528652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54818150966786020792408080368414006913707961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54818150966786020792408080368414006913707961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54818150966786020792408080368414006913707961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54818150966786020792408080368414006913707961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (54818150966786020792408080368414006913707961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50442430773458485553458601218671168800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50442430773458485553458601218671168799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54818150966786020792408080368414006913707961 : Int) * 3 ≤ (4 : Int) * 50442430773458485553458601218671168800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37315270193475879836610163769442654458876117 rfl
  have hBridge42 : (q11EdgeS002G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50442430773458485553458601218671168800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50442430773458485553458601218671168799999999 rfl
  have hInt45 : (2 : Int) * 50442430773458485553458601218671168800000000 ≤ (54818150966786020792408080368414006913707961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63569591353441091270307038667899683141123883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54818150966786020792408080368414006913707961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G006082F03LogDown_exact : rdn (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK) = q11EdgeS002G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogArgument = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54818150966786020792408080368414006913707961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK) = N3.frac (54818150966786020792408080368414006913707961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50442430773458485553458601218671168800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194890759167 : Int) * 50442430773458485553458601218671168800000000 ≤ (54818150966786020792408080368414006913707961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34753035412139656046410254802353777399924736 rfl
  have hInt18 : (54818150966786020792408080368414006913707961 : Int) * 1099511627776 < ((1194890759167 : Int)+1) * 50442430773458485553458601218671168800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15689395361318829507048346416317391400075263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK)) = N3.frac (1194890759167) 1099511627776 := root129_rdn_cert (1194890759167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F03LogDown = N3.frac (1194890759167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194890759167 : Int) * 1099511627776 = (1194890759167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK)) = q11EdgeS002G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F03LogUp_exact : rup (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK) = q11EdgeS002G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogArgument = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54818150966786020792408080368414006913707961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (54818150966786020792408080368414006913707961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK) = N3.frac (54818150966786020792408080368414006913707961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50442430773458485553458601218671168800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194890759168 : Int)-1) * 50442430773458485553458601218671168800000000 < (54818150966786020792408080368414006913707961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34753035412139656046410254802353777399924735 rfl
  have hInt18 : (54818150966786020792408080368414006913707961 : Int) * 1099511627776 ≤ (1194890759168 : Int) * 50442430773458485553458601218671168800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15689395361318829507048346416317391400075264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK)) = N3.frac (1194890759168) 1099511627776 := root129_rup_cert (1194890759168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F03LogUp = N3.frac (1166885507) (1073741824) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194890759168 : Int) * 1073741824 = (1166885507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082F03LogArgument / pow2z q11EdgeS002G006082F03LogK)) = q11EdgeS002G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F03LogY_exact : logCoordinate q11EdgeS002G006082F03LogDown = q11EdgeS002G006082F03LogY := by
  have hBridge1 : q11EdgeS002G006082F03LogDown = N3.frac (1194890759167) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1194890759167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95379131391 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082F03LogDown - (1 : Rat)) = N3.frac (95379131391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1194890759167 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294402386943 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082F03LogDown + (1 : Rat)) = N3.frac (2294402386943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95379131391 : Int) * 1099511627776 * (2294402386943 : Int) = (95379131391 : Int) * 1099511627776 * (2294402386943 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082F03LogDown - (1 : Rat)) / (q11EdgeS002G006082F03LogDown + (1 : Rat))) = N3.frac (95379131391) (2294402386943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082F03LogDown = ((q11EdgeS002G006082F03LogDown - (1 : Rat)) / (q11EdgeS002G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082F03LogDown = N3.frac (95379131391) (2294402386943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt23 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95379131391 : Int) * 2294402386943 = (95379131391 : Int) * 2294402386943 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082F03LogDown = q11EdgeS002G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082F03LogH0 : Rat := ((1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588 : Rat) / 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865)
def q11EdgeS002G006082F03LogH1 : Rat := ((295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049 : Rat) / 887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155)
def q11EdgeS002G006082F03LogH2 : Rat := ((11247207380448915189477042507414440651041748208203984534531903373177144599648 : Rat) / 56166614135290280544912836049637509599628121449729767573413282843020570900865)
def q11EdgeS002G006082F03LogH3 : Rat := ((305249656871705915148127508395309069350616602474295 : Rat) / 2133875457034309289362015211876398302690850281984077)
def q11EdgeS002G006082F03LogH4 : Rat := ((57988980053651209640091668 : Rat) / 521163949007763853791639651)
def q11EdgeS002G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F03LogP1 : Rat := ((9097178704901641594881 : Rat) / 5264282313209735896885249)
def q11EdgeS002G006082F03LogP2 : Rat := ((82758660388915909047997014794067553325404161 : Rat) / 27712668273172847913792405349044133801179873792001)
def q11EdgeS002G006082F03LogP3 : Rat := ((752870322936232815981516536808794258446701136199758266897953699841 : Rat) / 145887309442312416999773600128928596362670445323973422268605929462391093249)
def q11EdgeS002G006082F03LogP4 : Rat := ((6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921 : Rat) / 767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001)
def q11EdgeS002G006082F03LogP5 : Rat := ((62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401 : Rat) / 4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249)
def q11EdgeS002G006082F03LogP6 : Rat := ((566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281 : Rat) / 21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001)
theorem q11EdgeS002G006082F03LogH6_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 6 0 = q11EdgeS002G006082F03LogH6 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082F03LogH5_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 5 1 = q11EdgeS002G006082F03LogH5 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5264282313209735896885249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH6)) = q11EdgeS002G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 5 0 q11EdgeS002G006082F03LogH6 q11EdgeS002G006082F03LogH5 q11EdgeS002G006082F03LogH6_exact hBridge32
theorem q11EdgeS002G006082F03LogH4_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 4 2 = q11EdgeS002G006082F03LogH4 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH4 = N3.frac (57988980053651209640091668) (521163949007763853791639651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57907105445307094865737739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (1 : Int) * (57907105445307094865737739 : Int) = (9097178704901641594881 : Int) * 5264282313209735896885249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH5) = N3.frac (9097178704901641594881) (57907105445307094865737739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57907105445307094865737739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521163949007763853791639651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57907105445307094865737739 + (9097178704901641594881 : Int) * 9) * (521163949007763853791639651 : Int) = (57988980053651209640091668 : Int) * 9 * 57907105445307094865737739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH5)) = N3.frac (57988980053651209640091668) (521163949007763853791639651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521163949007763853791639651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521163949007763853791639651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57988980053651209640091668 : Int) * 521163949007763853791639651 = (57988980053651209640091668 : Int) * 521163949007763853791639651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH5)) = q11EdgeS002G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 4 1 q11EdgeS002G006082F03LogH5 q11EdgeS002G006082F03LogH4 q11EdgeS002G006082F03LogH5_exact hBridge32
theorem q11EdgeS002G006082F03LogH3_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 3 3 = q11EdgeS002G006082F03LogH3 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH3 = N3.frac (305249656871705915148127508395309069350616602474295) (2133875457034309289362015211876398302690850281984077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH4 = N3.frac (57988980053651209640091668) (521163949007763853791639651) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521163949007763853791639651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304839351004901327051716458839485471812978611712011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (57988980053651209640091668 : Int) * (304839351004901327051716458839485471812978611712011 : Int) = (58615123829226870915864222260513933948284394612 : Int) * 5264282313209735896885249 * 521163949007763853791639651 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH4) = N3.frac (58615123829226870915864222260513933948284394612) (304839351004901327051716458839485471812978611712011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304839351004901327051716458839485471812978611712011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2133875457034309289362015211876398302690850281984077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304839351004901327051716458839485471812978611712011 + (58615123829226870915864222260513933948284394612 : Int) * 7) * (2133875457034309289362015211876398302690850281984077 : Int) = (305249656871705915148127508395309069350616602474295 : Int) * 7 * 304839351004901327051716458839485471812978611712011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH4)) = N3.frac (305249656871705915148127508395309069350616602474295) (2133875457034309289362015211876398302690850281984077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2133875457034309289362015211876398302690850281984077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2133875457034309289362015211876398302690850281984077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305249656871705915148127508395309069350616602474295 : Int) * 2133875457034309289362015211876398302690850281984077 = (305249656871705915148127508395309069350616602474295 : Int) * 2133875457034309289362015211876398302690850281984077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH4)) = q11EdgeS002G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 3 2 q11EdgeS002G006082F03LogH4 q11EdgeS002G006082F03LogH3 q11EdgeS002G006082F03LogH4_exact hBridge32
theorem q11EdgeS002G006082F03LogH2_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 2 4 = q11EdgeS002G006082F03LogH2 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH2 = N3.frac (11247207380448915189477042507414440651041748208203984534531903373177144599648) (56166614135290280544912836049637509599628121449729767573413282843020570900865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH3 = N3.frac (305249656871705915148127508395309069350616602474295) (2133875457034309289362015211876398302690850281984077) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2133875457034309289362015211876398302690850281984077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11233322827058056108982567209927501919925624289945953514682656568604114180173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (305249656871705915148127508395309069350616602474295 : Int) * (11233322827058056108982567209927501919925624289945953514682656568604114180173 : Int) = (2776910678171816098895059497387746223224783651606203969849360914606083895 : Int) * 5264282313209735896885249 * 2133875457034309289362015211876398302690850281984077 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH3) = N3.frac (2776910678171816098895059497387746223224783651606203969849360914606083895) (11233322827058056108982567209927501919925624289945953514682656568604114180173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11233322827058056108982567209927501919925624289945953514682656568604114180173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56166614135290280544912836049637509599628121449729767573413282843020570900865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11233322827058056108982567209927501919925624289945953514682656568604114180173 + (2776910678171816098895059497387746223224783651606203969849360914606083895 : Int) * 5) * (56166614135290280544912836049637509599628121449729767573413282843020570900865 : Int) = (11247207380448915189477042507414440651041748208203984534531903373177144599648 : Int) * 5 * 11233322827058056108982567209927501919925624289945953514682656568604114180173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH3)) = N3.frac (11247207380448915189477042507414440651041748208203984534531903373177144599648) (56166614135290280544912836049637509599628121449729767573413282843020570900865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56166614135290280544912836049637509599628121449729767573413282843020570900865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56166614135290280544912836049637509599628121449729767573413282843020570900865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11247207380448915189477042507414440651041748208203984534531903373177144599648 : Int) * 56166614135290280544912836049637509599628121449729767573413282843020570900865 = (11247207380448915189477042507414440651041748208203984534531903373177144599648 : Int) * 56166614135290280544912836049637509599628121449729767573413282843020570900865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH3)) = q11EdgeS002G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 2 3 q11EdgeS002G006082F03LogH3 q11EdgeS002G006082F03LogH2 q11EdgeS002G006082F03LogH3_exact hBridge32
theorem q11EdgeS002G006082F03LogH1_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 1 5 = q11EdgeS002G006082F03LogH1 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH1 = N3.frac (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049) (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH2 = N3.frac (11247207380448915189477042507414440651041748208203984534531903373177144599648) (56166614135290280544912836049637509599628121449729767573413282843020570900865) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56166614135290280544912836049637509599628121449729767573413282843020570900865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (11247207380448915189477042507414440651041748208203984534531903373177144599648 : Int) * (295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385 : Int) = (102317855471032447222077990024539798507449074750859248024048448639347288447614415869156178951201888 : Int) * 5264282313209735896885249 * 56166614135290280544912836049637509599628121449729767573413282843020570900865 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH2) = N3.frac (102317855471032447222077990024539798507449074750859248024048448639347288447614415869156178951201888) (295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385 + (102317855471032447222077990024539798507449074750859248024048448639347288447614415869156178951201888 : Int) * 3) * (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 : Int) = (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049 : Int) * 3 * 295676913385284568184065456149605779319565397876420495120937560554912954558564977908570565319459840385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH2)) = N3.frac (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049) (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049 : Int) * 887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 = (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049 : Int) * 887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH2)) = q11EdgeS002G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 1 4 q11EdgeS002G006082F03LogH2 q11EdgeS002G006082F03LogH1 q11EdgeS002G006082F03LogH2_exact hBridge32
theorem q11EdgeS002G006082F03LogH0_exact : hsum (q11EdgeS002G006082F03LogY ^ 2) 0 6 = q11EdgeS002G006082F03LogH0 := by
  have hBridge1 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt2 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge6 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge8 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F03LogH0 = N3.frac (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588) (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F03LogH1 = N3.frac (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049) (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155) := rfl
  have hInt19 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9097178704901641594881 : Int) * (295983866951697665525731690119679398715087745100673072865009705900830996423907821156178033856313446049 : Int) * (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) = (897539377142474921774858562103273283240804200347698077048078475532973783939548134506638707685343917726133670260888502691723 : Int) * 5264282313209735896885249 * 887030740155853704552196368448817337958696193629261485362812681664738863675694933725711695958379521155 := rfl
  have hBridge23 : ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH1) = N3.frac (897539377142474921774858562103273283240804200347698077048078475532973783939548134506638707685343917726133670260888502691723) (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 + (897539377142474921774858562103273283240804200347698077048078475532973783939548134506638707685343917726133670260888502691723 : Int) * 1) * (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) = (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588 : Int) * 1 * 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH1)) = N3.frac (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588) (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588 : Int) * 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 = (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588 : Int) * 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F03LogY ^ 2) * q11EdgeS002G006082F03LogH1)) = q11EdgeS002G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 0 5 q11EdgeS002G006082F03LogH1 q11EdgeS002G006082F03LogH0 q11EdgeS002G006082F03LogH1_exact hBridge32
theorem q11EdgeS002G006082F03LogP0_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F03LogP0 := by
  have hBridge1 : q11EdgeS002G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082F03LogP1_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F03LogP1 := by
  have hBridge1 : q11EdgeS002G006082F03LogP1 = N3.frac (9097178704901641594881) (5264282313209735896885249) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9097178704901641594881 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 1 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP0 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9097178704901641594881 : Int) * 5264282313209735896885249 = (9097178704901641594881 : Int) * 5264282313209735896885249 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP0 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 0 q11EdgeS002G006082F03LogP0 q11EdgeS002G006082F03LogP1 q11EdgeS002G006082F03LogP0_exact hBridge19
theorem q11EdgeS002G006082F03LogP2_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F03LogP2 := by
  have hBridge1 : q11EdgeS002G006082F03LogP2 = N3.frac (82758660388915909047997014794067553325404161) (27712668273172847913792405349044133801179873792001) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP1 = N3.frac (9097178704901641594881) (5264282313209735896885249) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27712668273172847913792405349044133801179873792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9097178704901641594881 : Int) * (9097178704901641594881 : Int) * (27712668273172847913792405349044133801179873792001 : Int) = (82758660388915909047997014794067553325404161 : Int) * 5264282313209735896885249 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP1 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (82758660388915909047997014794067553325404161) (27712668273172847913792405349044133801179873792001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27712668273172847913792405349044133801179873792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27712668273172847913792405349044133801179873792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82758660388915909047997014794067553325404161 : Int) * 27712668273172847913792405349044133801179873792001 = (82758660388915909047997014794067553325404161 : Int) * 27712668273172847913792405349044133801179873792001 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP1 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 1 q11EdgeS002G006082F03LogP1 q11EdgeS002G006082F03LogP2 q11EdgeS002G006082F03LogP1_exact hBridge19
theorem q11EdgeS002G006082F03LogP3_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F03LogP3 := by
  have hBridge1 : q11EdgeS002G006082F03LogP3 = N3.frac (752870322936232815981516536808794258446701136199758266897953699841) (145887309442312416999773600128928596362670445323973422268605929462391093249) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP2 = N3.frac (82758660388915909047997014794067553325404161) (27712668273172847913792405349044133801179873792001) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (27712668273172847913792405349044133801179873792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145887309442312416999773600128928596362670445323973422268605929462391093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82758660388915909047997014794067553325404161 : Int) * (9097178704901641594881 : Int) * (145887309442312416999773600128928596362670445323973422268605929462391093249 : Int) = (752870322936232815981516536808794258446701136199758266897953699841 : Int) * 27712668273172847913792405349044133801179873792001 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP2 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (752870322936232815981516536808794258446701136199758266897953699841) (145887309442312416999773600128928596362670445323973422268605929462391093249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145887309442312416999773600128928596362670445323973422268605929462391093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145887309442312416999773600128928596362670445323973422268605929462391093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (752870322936232815981516536808794258446701136199758266897953699841 : Int) * 145887309442312416999773600128928596362670445323973422268605929462391093249 = (752870322936232815981516536808794258446701136199758266897953699841 : Int) * 145887309442312416999773600128928596362670445323973422268605929462391093249 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP2 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 2 q11EdgeS002G006082F03LogP2 q11EdgeS002G006082F03LogP3 q11EdgeS002G006082F03LogP2_exact hBridge19
theorem q11EdgeS002G006082F03LogP4_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F03LogP4 := by
  have hBridge1 : q11EdgeS002G006082F03LogP4 = N3.frac (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921) (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP3 = N3.frac (752870322936232815981516536808794258446701136199758266897953699841) (145887309442312416999773600128928596362670445323973422268605929462391093249) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (145887309442312416999773600128928596362670445323973422268605929462391093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (752870322936232815981516536808794258446701136199758266897953699841 : Int) * (9097178704901641594881 : Int) * (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 : Int) = (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921 : Int) * 145887309442312416999773600128928596362670445323973422268605929462391093249 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP3 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921) (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921 : Int) * 767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 = (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921 : Int) * 767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP3 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 3 q11EdgeS002G006082F03LogP3 q11EdgeS002G006082F03LogP4 q11EdgeS002G006082F03LogP3_exact hBridge19
theorem q11EdgeS002G006082F03LogP5_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F03LogP5 := by
  have hBridge1 : q11EdgeS002G006082F03LogP5 = N3.frac (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401) (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP4 = N3.frac (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921) (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6848995869367919122243801567344299603524158692621523713748317386544088828463933996113921 : Int) * (9097178704901641594881 : Int) * (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 : Int) = (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401 : Int) * 767991982818920956322247938050924102128741293185507779534902754688085596256012929632650819011584001 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP4 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401) (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401 : Int) * 4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 = (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401 : Int) * 4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP4 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 4 q11EdgeS002G006082F03LogP4 q11EdgeS002G006082F03LogP5 q11EdgeS002G006082F03LogP4_exact hBridge19
theorem q11EdgeS002G006082F03LogP6_exact : (q11EdgeS002G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F03LogP6 := by
  have hBridge1 : q11EdgeS002G006082F03LogP6 = N3.frac (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281) (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001) := rfl
  have hBridge2 : q11EdgeS002G006082F03LogP5 = N3.frac (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401) (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249) := rfl
  have hBridge3 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hInt4 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge8 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge10 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge9.trans hBridge8
  have hInt11 : (4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62306539372773139338660956045202503037472421630198425872571195432874216042420203401628337156782055386606438401 : Int) * (9097178704901641594881 : Int) * (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 : Int) = (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281 : Int) * 4042926611840520959429462476008089937826315163768825604693319207086367705053454847104799497011773958902977222708185621301249 * 5264282313209735896885249 := rfl
  have hBridge15 : (q11EdgeS002G006082F03LogP5 * (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281) (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281 : Int) * 21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 = (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281 : Int) * 21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 := rfl
  have hBridge19 : (q11EdgeS002G006082F03LogP5 * (q11EdgeS002G006082F03LogY ^ 2)) = q11EdgeS002G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03LogY ^ 2) 5 q11EdgeS002G006082F03LogP5 q11EdgeS002G006082F03LogP6 q11EdgeS002G006082F03LogP5_exact hBridge19
def q11EdgeS002G006082F03LogPositive : QI := ⟨((975520955673 : Rat) / 274877906944), ((1951041911347 : Rat) / 549755813888)⟩
theorem q11EdgeS002G006082F03LogPositive_exact : logPos q11EdgeS002G006082F03LogArgument q11EdgeS002G006082F03LogK = q11EdgeS002G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082F03LogArgument q11EdgeS002G006082F03LogK q11EdgeS002G006082F03LogDown q11EdgeS002G006082F03LogUp q11EdgeS002G006082F03LogY q11EdgeS002G006082F03LogH0 q11EdgeS002G006082F03LogP6 q11EdgeS002G006082F03LogPositive
    q11EdgeS002G006082F03LogDown_exact q11EdgeS002G006082F03LogUp_exact q11EdgeS002G006082F03LogY_exact q11EdgeS002G006082F03LogH0_exact q11EdgeS002G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03LogDown = N3.frac (1194890759167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F03LogUp = N3.frac (1166885507) (1073741824) := rfl
  have hBridge6 : q11EdgeS002G006082F03LogY = N3.frac (95379131391) (2294402386943) := rfl
  have hBridge7 : q11EdgeS002G006082F03LogH0 = N3.frac (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588) (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865) := rfl
  have hBridge8 : q11EdgeS002G006082F03LogP6 = N3.frac (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281) (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1194890759167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194890759166 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294402386943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294402386942 rfl
  have hInt15 : (0 : Int) * 2294402386943 ≤ (95379131391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95379131391 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G006082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95379131391 : Int) * (1557424284935743044302117911825217899346372142251345555883975973203784540229519664269854445057218318095372364412912352703672588 : Int) * (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) = (148545775504420457814706038211552010648962641574973230321201677499690860881005881355212655195557816474590553614409499865490521859097009908 : Int) * 2294402386943 * 1556526745558600569380343053263114626063131338050997857806927894728251566445580116135347806349532974177646230742651464200980865 := rfl
  have hBridge21 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0) = N3.frac (148545775504420457814706038211552010648962641574973230321201677499690860881005881355212655195557816474590553614409499865490521859097009908) (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (148545775504420457814706038211552010648962641574973230321201677499690860881005881355212655195557816474590553614409499865490521859097009908 : Int) * (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) = (297091551008840915629412076423104021297925283149946460642403354999381721762011762710425310391115632949181107228818999730981043718194019816 : Int) * 1 * 3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) = N3.frac (297091551008840915629412076423104021297925283149946460642403354999381721762011762710425310391115632949181107228818999730981043718194019816) (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48832011631577171742911334209375022448241709578683148988319491002746844808207147568823149781920163842464985491074656497106858467629043285243264832612114351954943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95379131391 : Int) * (566813723158107488146474087951803777991510051208869964287982687512006126414117686334991975851830218738829543615366118470140723425281 : Int) * (48832011631577171742911334209375022448241709578683148988319491002746844808207147568823149781920163842464985491074656497106858467629043285243264832612114351954943 : Int) = (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 2294402386943 * 21283107056317017702405922496284502004630248056374199164190819138607233979968728085916765254314311982957722260294722516754275696752069758005413376001 := rfl
  have hBridge31 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) = N3.frac (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871) (48832011631577171742911334209375022448241709578683148988319491002746844808207147568823149781920163842464985491074656497106858467629043285243264832612114351954943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294402386943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95379131391 : Int) * (95379131391 : Int) * (5264282313209735896885249 : Int) = (9097178704901641594881 : Int) * 2294402386943 * 2294402386943 := rfl
  have hBridge36 : (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) = N3.frac (9097178704901641594881) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G006082F03LogY ^ 2) = (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogY) := pow_two q11EdgeS002G006082F03LogY
  have hBridge38 : (q11EdgeS002G006082F03LogY ^ 2) = N3.frac (9097178704901641594881) (5264282313209735896885249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5264282313209735896885249 - (9097178704901641594881 : Int) * 1) * (5264282313209735896885249 : Int) = (5255185134504834255290368 : Int) * 1 * 5264282313209735896885249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2)) = N3.frac (5255185134504834255290368) (5264282313209735896885249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48832011631577171742911334209375022448241709578683148988319491002746844808207147568823149781920163842464985491074656497106858467629043285243264832612114351954943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5264282313209735896885249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48747625287931130610069179764215871957728273229492265634126199033433002239063343175101034781859293147112034276882864286405019790579865266346334552855460735614976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5255185134504834255290368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 5264282313209735896885249 * (48747625287931130610069179764215871957728273229492265634126199033433002239063343175101034781859293147112034276882864286405019790579865266346334552855460735614976 : Int) = (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 48832011631577171742911334209375022448241709578683148988319491002746844808207147568823149781920163842464985491074656497106858467629043285243264832612114351954943 * (5255185134504834255290368 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))) = N3.frac (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871) (48747625287931130610069179764215871957728273229492265634126199033433002239063343175101034781859293147112034276882864286405019790579865266346334552855460735614976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48747625287931130610069179764215871957728273229492265634126199033433002239063343175101034781859293147112034276882864286405019790579865266346334552855460735614976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * (24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 : Int) = (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 1 * 48747625287931130610069179764215871957728273229492265634126199033433002239063343175101034781859293147112034276882864286405019790579865266346334552855460735614976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2)))) = N3.frac (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871) (24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G006082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1166885507 : Int) * 1099511627776 - (1194890759167 : Int) * 1073741824) * (1099511627776 : Int) = (1 : Int) * 1073741824 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194890759167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1194890759167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1194890759167 : Int) = (1 : Int) * 1099511627776 * (1194890759167 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) / q11EdgeS002G006082F03LogDown) = N3.frac (1) (1194890759167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((297091551008840915629412076423104021297925283149946460642403354999381721762011762710425310391115632949181107228818999730981043718194019816 : Int) * 24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 - (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695) * (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) = (111519364460617530904667766837267107988921598884069916426993241206752472206971558534517974638334013029388882178435131978178819398123642178617469300648981732293687 : Int) * 3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 * 24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) = N3.frac (111519364460617530904667766837267107988921598884069916426993241206752472206971558534517974638334013029388882178435131978178819398123642178617469300648981732293687) (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((111519364460617530904667766837267107988921598884069916426993241206752472206971558534517974638334013029388882178435131978178819398123642178617469300648981732293687 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) * (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Int) = (90742973913524892623878990551927978041791974178365932490393786906125968399315367915462876241054461647038781715914865946200016412415459665135664561210308375622068707739525759003 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogK : Rat) * L2.lo)) = N3.frac (90742973913524892623878990551927978041791974178365932490393786906125968399315367915462876241054461647038781715914865946200016412415459665135664561210308375622068707739525759003) (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((297091551008840915629412076423104021297925283149946460642403354999381721762011762710425310391115632949181107228818999730981043718194019816 : Int) * 24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 + (54062200575319033578823527088131982616502431256747946708456978514540927221249086482282124905702413580915093354042570180133223969839668070095871 : Int) * 3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695) * (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) = (111519364460617536851509830122360801659509578578588004242260679449026610137239195134019968975733526080422621805700625878839088342806361993272105983012469442839497 : Int) * 3571298680350272770268977979831078783057863421033114926415195068906390220389717784773281155343867387326477494329366467019444410937868845695 * 24373812643965565305034589882107935978864136614746132817063099516716501119531671587550517390929646573556017138441432143202509895289932633173167276427730367807488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) = N3.frac (111519364460617536851509830122360801659509578578588004242260679449026610137239195134019968975733526080422621805700625878839088342806361993272105983012469442839497) (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194890759167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((111519364460617536851509830122360801659509578578588004242260679449026610137239195134019968975733526080422621805700625878839088342806361993272105983012469442839497 : Int) * 1194890759167 + (1 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) * (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) = (111519364461739446687311604156499102481212427015809160979648338942838739734563147589845382114770476706201090820574458890991748780986756148504517878249757334275017 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 * 1194890759167 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) / q11EdgeS002G006082F03LogDown)) = N3.frac (111519364461739446687311604156499102481212427015809160979648338942838739734563147589845382114770476706201090820574458890991748780986756148504517878249757334275017) (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((111519364461739446687311604156499102481212427015809160979648338942838739734563147589845382114770476706201090820574458890991748780986756148504517878249757334275017 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840) * (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Int) = (90742973913546291469348401177315599443601196215668310705169687466603062173200788551113977263475491183541402430572553700269169894775050344481133822356958824919095361048730353637 : Int) * 1340559695418106091776902443515936478837527513811037304938470473419407561574241937315278456501130561545580942614278767876138044240946294824524200203525170229411840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) / q11EdgeS002G006082F03LogDown)) + ((q11EdgeS002G006082F03LogK : Rat) * L2.hi)) = N3.frac (90742973913546291469348401177315599443601196215668310705169687466603062173200788551113977263475491183541402430572553700269169894775050344481133822356958824919095361048730353637) (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902083822692 : Int) * 25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 ≤ (90742973913524892623878990551927978041791974178365932490393786906125968399315367915462876241054461647038781715914865946200016412415459665135664561210308375622068707739525759003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2720013998017519138188234996844997173968178249586114733143086028212912730849875088831843232188469819202851624759757129180916402031301291400001707427199489598776695670416867328 rfl
  have hInt114 : (90742973913524892623878990551927978041791974178365932490393786906125968399315367915462876241054461647038781715914865946200016412415459665135664561210308375622068707739525759003 : Int) * 1099511627776 < ((3902083822692 : Int)+1) * 25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22849133024575141608899290247218122310695356178267227417325177090901153613873672604712133675563196470042390353204239145312073028223564256247936071112938187201223304329583132671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogK : Rat) * L2.lo))) = N3.frac (3902083822692) 1099511627776 := root129_rdn_cert (3902083822692 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902083822694 : Int)-1) * 25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 < (90742973913546291469348401177315599443601196215668310705169687466603062173200788551113977263475491183541402430572553700269169894775050344481133822356958824919095361048730353637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679146390023617926394468216854551331853506665984132889154929395652569605329030164051924418208115593168294755712273914260376183991005317677731685542592309659937585517991821311 rfl
  have hInt118 : (90742973913546291469348401177315599443601196215668310705169687466603062173200788551113977263475491183541402430572553700269169894775050344481133822356958824919095361048730353637 : Int) * 1099511627776 ≤ (3902083822694 : Int) * 25569147022592660747087525244063119484663534427853342150468263119114066344723547693543976907751666289245241977963996274492989430254865547647937778540137676800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24890000632569042820693057027208568152810027761869209261313333723461496739394517529492052489543550696076947222251722360232613246263860229970206092997545367140062414482008178688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) / q11EdgeS002G006082F03LogDown)) + ((q11EdgeS002G006082F03LogK : Rat) * L2.hi))) = N3.frac (3902083822694) 1099511627776 := root129_rup_cert (3902083822694 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G006082F03LogPositive.lo = N3.frac (975520955673) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G006082F03LogPositive.hi = N3.frac (1951041911347) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902083822692 : Int) * 274877906944 = (975520955673 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogK : Rat) * L2.lo))) = q11EdgeS002G006082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902083822694 : Int) * 549755813888 = (1951041911347 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F03LogY * q11EdgeS002G006082F03LogP6) / ((1 : Rat) - (q11EdgeS002G006082F03LogY ^ 2))))) + ((q11EdgeS002G006082F03LogUp - q11EdgeS002G006082F03LogDown) / q11EdgeS002G006082F03LogDown)) + ((q11EdgeS002G006082F03LogK : Rat) * L2.hi))) = q11EdgeS002G006082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G006082F03LogValue : QI := ⟨((975520955673 : Rat) / 274877906944), ((1951041911347 : Rat) / 549755813888)⟩
theorem q11EdgeS002G006082F03LogValue_exact : logI q11EdgeS002G006082F03LogArgument = q11EdgeS002G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082F03LogArgument q11EdgeS002G006082F03LogK q11EdgeS002G006082F03LogPositive q11EdgeS002G006082F03LogValue q11EdgeS002G006082F03LogK_exact q11EdgeS002G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03LogArgument = N3.frac (54818150966786020792408080368414006913707961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (54818150966786020792408080368414006913707961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54818150966786020792408080368414006913707960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F03LogPositive.lo = N3.frac (975520955673) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G006082F03LogPositive.hi = N3.frac (1951041911347) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G006082F03LogValue.lo = N3.frac (975520955673) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G006082F03LogValue.hi = N3.frac (1951041911347) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975520955673 : Int) * 274877906944 = (975520955673 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G006082F03LogPositive.lo = q11EdgeS002G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951041911347 : Int) * 549755813888 = (1951041911347 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G006082F03LogPositive.hi = q11EdgeS002G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082F03AtanMagnitude : Rat := ((2467161627073406658823 : Rat) / 63396915325000000000)
def q11EdgeS002G006082F03AtanReduced : Rat := ((63396915325000000000 : Rat) / 2467161627073406658823)
def q11EdgeS002G006082F03AtanRatio : Rat := ((63396915325000000000 : Rat) / 2467161627073406658823)
def q11EdgeS002G006082F03AtanDown : Rat := ((28253376187 : Rat) / 1099511627776)
def q11EdgeS002G006082F03AtanUp : Rat := ((7063344047 : Rat) / 274877906944)
def q11EdgeS002G006082F03AtanIndex : Nat := 0
theorem q11EdgeS002G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082F03AtanArgument = q11EdgeS002G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082F03AtanArgument = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (0 : Int) * 63396915325000000000 ≤ (2467161627073406658823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2467161627073406658823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082F03AtanMagnitude = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2467161627073406658823 : Int) * 63396915325000000000 = (2467161627073406658823 : Int) * 63396915325000000000 := rfl
  have hBridge11 : q11EdgeS002G006082F03AtanArgument = q11EdgeS002G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082F03AtanMagnitude = q11EdgeS002G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G006082F03AtanMagnitude = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (1 : Int) * 63396915325000000000 < (2467161627073406658823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403764711748406658822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63396915325000000000 * (2467161627073406658823 : Int) = (63396915325000000000 : Int) * 1 * (2467161627073406658823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082F03AtanMagnitude) = N3.frac (63396915325000000000) (2467161627073406658823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082F03AtanReduced = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hInt14 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63396915325000000000 : Int) * 2467161627073406658823 = (63396915325000000000 : Int) * 2467161627073406658823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082F03AtanMagnitude) = q11EdgeS002G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082F03AtanIndex_exact : atIdx q11EdgeS002G006082F03AtanReduced = q11EdgeS002G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G006082F03AtanReduced = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2467161627073406658823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2467161627073406658822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63396915325000000000 : Int) * 8 < (1 : Int) * 2467161627073406658823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959986304473406658822 rfl
  have hBridge13 : q11EdgeS002G006082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082F03AtanIndex]
theorem q11EdgeS002G006082F03AtanRatio_exact : (q11EdgeS002G006082F03AtanReduced - (q11EdgeS002G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082F03AtanReduced * ((q11EdgeS002G006082F03AtanIndex : Rat) / 4)) = q11EdgeS002G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G006082F03AtanReduced = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63396915325000000000 : Int) * 1 - (0 : Int) * 2467161627073406658823) * (2467161627073406658823 : Int) = (63396915325000000000 : Int) * 2467161627073406658823 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082F03AtanReduced - ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (63396915325000000000) (2467161627073406658823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63396915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2467161627073406658823 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082F03AtanReduced * ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082F03AtanReduced * ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63396915325000000000 : Int) * 1 * (2467161627073406658823 : Int) = (63396915325000000000 : Int) * 2467161627073406658823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F03AtanReduced - ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F03AtanReduced * ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63396915325000000000) (2467161627073406658823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082F03AtanRatio = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hInt35 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2467161627073406658823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63396915325000000000 : Int) * 2467161627073406658823 = (63396915325000000000 : Int) * 2467161627073406658823 := rfl
  have hBridge38 : ((q11EdgeS002G006082F03AtanReduced - ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F03AtanReduced * ((q11EdgeS002G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082F03AtanDown_exact : rdn q11EdgeS002G006082F03AtanRatio = q11EdgeS002G006082F03AtanDown := by
  have hBridge1 : q11EdgeS002G006082F03AtanRatio = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hInt2 : 0 < (2467161627073406658823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28253376187 : Int) * 2467161627073406658823 ≤ (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1132027871843018352099 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 < ((28253376187 : Int)+1) * 2467161627073406658823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335133755230388306723 rfl
  have hBridge5 : (rdn q11EdgeS002G006082F03AtanRatio) = N3.frac (28253376187) 1099511627776 := root129_rdn_cert (28253376187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28253376187 : Int) * 1099511627776 = (28253376187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082F03AtanRatio) = q11EdgeS002G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082F03AtanUp_exact : rup q11EdgeS002G006082F03AtanRatio = q11EdgeS002G006082F03AtanUp := by
  have hBridge1 : q11EdgeS002G006082F03AtanRatio = N3.frac (63396915325000000000) (2467161627073406658823) := rfl
  have hInt2 : 0 < (2467161627073406658823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28253376188 : Int)-1) * 2467161627073406658823 < (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132027871843018352098 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 ≤ (28253376188 : Int) * 2467161627073406658823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335133755230388306724 rfl
  have hBridge5 : (rup q11EdgeS002G006082F03AtanRatio) = N3.frac (28253376188) 1099511627776 := root129_rup_cert (28253376188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F03AtanUp = N3.frac (7063344047) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28253376188 : Int) * 274877906944 = (7063344047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082F03AtanRatio) = q11EdgeS002G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082F03AtanH0 : Rat := ((8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082F03AtanH1 : Rat := ((2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082F03AtanH2 : Rat := ((1223847821325817013347296855699596299869429288870758397552724973121184668013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082F03AtanH3 : Rat := ((144614395008127003295017711247258474291833781635279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082F03AtanH4 : Rat := ((13290999736367243673837215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F03AtanP1 : Rat := ((798253265964138658969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082F03AtanP2 : Rat := ((637208276622413890799014921288541684142961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082F03AtanP3 : Rat := ((508653587913222193818348841144936260573073013872916190620867209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082F03AtanP4 : Rat := ((406034387796106741016384172444662761506660361241349807261226175730218271393085847521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082F03AtanP5 : Rat := ((324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082F03AtanP6 : Rat := ((258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082F03AtanH6_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 6 0 = q11EdgeS002G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082F03AtanH5_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 5 1 = q11EdgeS002G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-798253265964138658969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH6)) = q11EdgeS002G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 5 0 q11EdgeS002G006082F03AtanH6 q11EdgeS002G006082F03AtanH5 q11EdgeS002G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61c6c0b9644b04f2 : q11EdgeS002G006082F03AtanH4 = N3.frac (13290999736367243673837215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanH4_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 4 2 = q11EdgeS002G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH4 = N3.frac (13290999736367243673837215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61c6c0b9644b04f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-798253265964138658969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-798253265964138658969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH5) = N3.frac (-798253265964138658969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-798253265964138658969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290999736367243673837215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH5)) = N3.frac (13290999736367243673837215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290999736367243673837215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290999736367243673837215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH5)) = q11EdgeS002G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 4 1 q11EdgeS002G006082F03AtanH5 q11EdgeS002G006082F03AtanH4 q11EdgeS002G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96e22ae6406b5bbb : q11EdgeS002G006082F03AtanH3 = N3.frac (144614395008127003295017711247258474291833781635279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanH3_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 3 3 = q11EdgeS002G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH3 = N3.frac (144614395008127003295017711247258474291833781635279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96e22ae6406b5bbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH4 = N3.frac (13290999736367243673837215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61c6c0b9644b04f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-798253265964138658969 : Int) * (13290999736367243673837215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10609583947483658163869598807649236300505731335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH4) = N3.frac (-10609583947483658163869598807649236300505731335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10609583947483658163869598807649236300505731335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144614395008127003295017711247258474291833781635279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH4)) = N3.frac (144614395008127003295017711247258474291833781635279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144614395008127003295017711247258474291833781635279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144614395008127003295017711247258474291833781635279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH4)) = q11EdgeS002G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 3 2 q11EdgeS002G006082F03AtanH4 q11EdgeS002G006082F03AtanH3 q11EdgeS002G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de35c0ec929e20c6 : q11EdgeS002G006082F03AtanH2 = N3.frac (1223847821325817013347296855699596299869429288870758397552724973121184668013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanH2_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 2 4 = q11EdgeS002G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH2 = N3.frac (1223847821325817013347296855699596299869429288870758397552724973121184668013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de35c0ec929e20c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH3 = N3.frac (144614395008127003295017711247258474291833781635279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96e22ae6406b5bbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-798253265964138658969 : Int) * (144614395008127003295017711247258474291833781635279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-115438913120665410785662463049246319803410332809108085109624874920167351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH3) = N3.frac (-115438913120665410785662463049246319803410332809108085109624874920167351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-115438913120665410785662463049246319803410332809108085109624874920167351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223847821325817013347296855699596299869429288870758397552724973121184668013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH3)) = N3.frac (1223847821325817013347296855699596299869429288870758397552724973121184668013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223847821325817013347296855699596299869429288870758397552724973121184668013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223847821325817013347296855699596299869429288870758397552724973121184668013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH3)) = q11EdgeS002G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 2 3 q11EdgeS002G006082F03AtanH3 q11EdgeS002G006082F03AtanH2 q11EdgeS002G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d696d441361c43d0 : q11EdgeS002G006082F03AtanH1 = N3.frac (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanH1_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 1 5 = q11EdgeS002G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH1 = N3.frac (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d696d441361c43d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH2 = N3.frac (1223847821325817013347296855699596299869429288870758397552724973121184668013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de35c0ec929e20c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-798253265964138658969 : Int) * (1223847821325817013347296855699596299869429288870758397552724973121184668013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-976940520416429056932233828853384169868050084398496998243855037215502528966053868587657289858597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH2) = N3.frac (-976940520416429056932233828853384169868050084398496998243855037215502528966053868587657289858597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-976940520416429056932233828853384169868050084398496998243855037215502528966053868587657289858597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH2)) = N3.frac (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH2)) = q11EdgeS002G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 1 4 q11EdgeS002G006082F03AtanH2 q11EdgeS002G006082F03AtanH1 q11EdgeS002G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d12937724101db6f : q11EdgeS002G006082F03AtanH0 = N3.frac (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanH0_exact : hsum (-q11EdgeS002G006082F03AtanDown ^ 2) 0 6 = q11EdgeS002G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge8 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (-798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F03AtanH0 = N3.frac (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d12937724101db6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F03AtanH1 = N3.frac (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d696d441361c43d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-798253265964138658969 : Int) * (2466088085968234716109317836796979308196255673237535452290589201997448280747673781407933553121886683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1968562868779394908525452865267793995279933984451015090406510252834251164288158878723776075955523288309165144950799609827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH1) = N3.frac (-1968562868779394908525452865267793995279933984451015090406510252834251164288158878723776075955523288309165144950799609827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1968562868779394908525452865267793995279933984451015090406510252834251164288158878723776075955523288309165144950799609827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH1)) = N3.frac (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F03AtanDown ^ 2)) * q11EdgeS002G006082F03AtanH1)) = q11EdgeS002G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F03AtanDown ^ 2) 0 5 q11EdgeS002G006082F03AtanH1 q11EdgeS002G006082F03AtanH0 q11EdgeS002G006082F03AtanH1_exact hBridge33
theorem q11EdgeS002G006082F03AtanP0_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c97c692747372e92 : q11EdgeS002G006082F03AtanP1 = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP1_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP1 = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97c692747372e92
  have hBridge2 : q11EdgeS002G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP0 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (798253265964138658969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (798253265964138658969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP0 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 0 q11EdgeS002G006082F03AtanP0 q11EdgeS002G006082F03AtanP1 q11EdgeS002G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_515d400f127af95e : q11EdgeS002G006082F03AtanP2 = N3.frac (637208276622413890799014921288541684142961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP2_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP2 = N3.frac (637208276622413890799014921288541684142961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_515d400f127af95e
  have hBridge2 : q11EdgeS002G006082F03AtanP1 = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97c692747372e92
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (798253265964138658969 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (637208276622413890799014921288541684142961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP1 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (637208276622413890799014921288541684142961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637208276622413890799014921288541684142961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (637208276622413890799014921288541684142961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP1 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 1 q11EdgeS002G006082F03AtanP1 q11EdgeS002G006082F03AtanP2 q11EdgeS002G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_69ee439c6a210d35 : q11EdgeS002G006082F03AtanP3 = N3.frac (508653587913222193818348841144936260573073013872916190620867209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP3_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP3 = N3.frac (508653587913222193818348841144936260573073013872916190620867209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69ee439c6a210d35
  have hBridge2 : q11EdgeS002G006082F03AtanP2 = N3.frac (637208276622413890799014921288541684142961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_515d400f127af95e
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637208276622413890799014921288541684142961 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (508653587913222193818348841144936260573073013872916190620867209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP2 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (508653587913222193818348841144936260573073013872916190620867209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508653587913222193818348841144936260573073013872916190620867209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (508653587913222193818348841144936260573073013872916190620867209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP2 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 2 q11EdgeS002G006082F03AtanP2 q11EdgeS002G006082F03AtanP3 q11EdgeS002G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d090a2d2a793eac : q11EdgeS002G006082F03AtanP4 = N3.frac (406034387796106741016384172444662761506660361241349807261226175730218271393085847521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP4_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP4 = N3.frac (406034387796106741016384172444662761506660361241349807261226175730218271393085847521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d090a2d2a793eac
  have hBridge2 : q11EdgeS002G006082F03AtanP3 = N3.frac (508653587913222193818348841144936260573073013872916190620867209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69ee439c6a210d35
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508653587913222193818348841144936260573073013872916190620867209 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (406034387796106741016384172444662761506660361241349807261226175730218271393085847521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP3 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (406034387796106741016384172444662761506660361241349807261226175730218271393085847521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (406034387796106741016384172444662761506660361241349807261226175730218271393085847521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (406034387796106741016384172444662761506660361241349807261226175730218271393085847521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP3 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 3 q11EdgeS002G006082F03AtanP3 q11EdgeS002G006082F03AtanP4 q11EdgeS002G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01d8d8b2477a1e6e : q11EdgeS002G006082F03AtanP5 = N3.frac (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP5_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP5 = N3.frac (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01d8d8b2477a1e6e
  have hBridge2 : q11EdgeS002G006082F03AtanP4 = N3.frac (406034387796106741016384172444662761506660361241349807261226175730218271393085847521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d090a2d2a793eac
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (406034387796106741016384172444662761506660361241349807261226175730218271393085847521 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP4 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP4 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 4 q11EdgeS002G006082F03AtanP4 q11EdgeS002G006082F03AtanP5 q11EdgeS002G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_74feff3a9fb6f1da : q11EdgeS002G006082F03AtanP6 = N3.frac (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanP6_exact : (q11EdgeS002G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G006082F03AtanP6 = N3.frac (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_74feff3a9fb6f1da
  have hBridge2 : q11EdgeS002G006082F03AtanP5 = N3.frac (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01d8d8b2477a1e6e
  have hBridge3 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28253376187 : Int) * (28253376187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (798253265964138658969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F03AtanDown ^ 2) = (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanDown) := pow_two q11EdgeS002G006082F03AtanDown
  have hBridge10 : (q11EdgeS002G006082F03AtanDown ^ 2) = N3.frac (798253265964138658969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324118276151991810449875336830992705274721949847470731302378610004375718041319854719521490552589753065849 : Int) * (798253265964138658969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F03AtanP5 * (q11EdgeS002G006082F03AtanDown ^ 2)) = N3.frac (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F03AtanP5 * (q11EdgeS002G006082F03AtanDown ^ 2)) = q11EdgeS002G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F03AtanDown ^ 2) 5 q11EdgeS002G006082F03AtanP5 q11EdgeS002G006082F03AtanP6 q11EdgeS002G006082F03AtanP5_exact hBridge19
def q11EdgeS002G006082F03AtanSeries : QI := ⟨((3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Rat) / (45045 * 2 ^ 520)), ((3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F03AtanShifted : QI := ⟨((3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Rat) / (45045 * 2 ^ 520)), ((3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F03AtanPositive : QI := ⟨((4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082F03AtanValue : QI := ⟨((424715416523 : Rat) / 274877906944), ((849430833047 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a1d8c31b0892670 : q11EdgeS002G006082F03AtanSeries.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcc8d502ef051003 : q11EdgeS002G006082F03AtanSeries.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanSeries_exact : atser q11EdgeS002G006082F03AtanRatio = q11EdgeS002G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082F03AtanRatio q11EdgeS002G006082F03AtanDown q11EdgeS002G006082F03AtanUp q11EdgeS002G006082F03AtanH0 q11EdgeS002G006082F03AtanP6 q11EdgeS002G006082F03AtanSeries
    q11EdgeS002G006082F03AtanDown_exact q11EdgeS002G006082F03AtanUp_exact q11EdgeS002G006082F03AtanH0_exact q11EdgeS002G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03AtanDown = N3.frac (28253376187) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F03AtanUp = N3.frac (7063344047) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082F03AtanH0 = N3.frac (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d12937724101db6f
  have hBridge7 : q11EdgeS002G006082F03AtanP6 = N3.frac (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_74feff3a9fb6f1da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28253376187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28253376187 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28253376187 : Int) * (8945527264702358868249234478125168350557150638168808456867828160160509759124066580512997373039722062637095325740619264938013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (252741347000700871690921191785241003880997468023010466141433712746686968526217008704468438223434039129609431499129020478633100525296431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) = N3.frac (252741347000700871690921191785241003880997468023010466141433712746686968526217008704468438223434039129609431499129020478633100525296431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28253376187 : Int) * (258728472496994059061399504213727928022189999493501636714350732676507625102732030953568273131344780117107611537903511211449681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) = N3.frac (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat)) = N3.frac (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((252741347000700871690921191785241003880997468023010466141433712746686968526217008704468438223434039129609431499129020478633100525296431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) - ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat))) = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((252741347000700871690921191785241003880997468023010466141433712746686968526217008704468438223434039129609431499129020478633100525296431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7309952863745456377365816323245746800078992939279241203990761911768443309401452591985692750767848533847439263141449511565259938914146347 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3972092020953260105279003962461940776079855059700175664703773332843356766009075043929096182552707635177303035688761568401206365905501928471184041222323961044483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) + ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat))) = N3.frac (3972092020953260105279003962461940776079855059700175664703773332843356766009075043929096182552707635177303035688761568401206365905501928471184041222323961044483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7063344047 : Int) * 1099511627776 - (28253376187 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082F03AtanUp - q11EdgeS002G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3972092020953260105279003962461940776079855059700175664703773332843356766009075043929096182552707635177303035688761568401206365905501928471184041222323961044483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) + ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F03AtanUp - q11EdgeS002G006082F03AtanDown)) = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082F03AtanSeries.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1d8c31b0892670
  have hBridge52 : q11EdgeS002G006082F03AtanSeries.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcc8d502ef051003
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) - ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat))) = q11EdgeS002G006082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanH0) + ((q11EdgeS002G006082F03AtanDown * q11EdgeS002G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F03AtanUp - q11EdgeS002G006082F03AtanDown)) = q11EdgeS002G006082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd63b8ff1ffb4a91 : q11EdgeS002G006082F03AtanShifted.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41b4a05b3658e819 : q11EdgeS002G006082F03AtanShifted.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanShifted_exact : atanS q11EdgeS002G006082F03AtanReduced = q11EdgeS002G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082F03AtanReduced q11EdgeS002G006082F03AtanRatio q11EdgeS002G006082F03AtanIndex q11EdgeS002G006082F03AtanSeries q11EdgeS002G006082F03AtanShifted
    q11EdgeS002G006082F03AtanIndex_exact q11EdgeS002G006082F03AtanRatio_exact q11EdgeS002G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03AtanSeries.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1d8c31b0892670
  have hBridge5 : q11EdgeS002G006082F03AtanSeries.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcc8d502ef051003
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082F03AtanSeries.lo) = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082F03AtanSeries.hi) = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082F03AtanShifted.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd63b8ff1ffb4a91
  have hBridge17 : q11EdgeS002G006082F03AtanShifted.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41b4a05b3658e819
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082F03AtanSeries.lo) = q11EdgeS002G006082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082F03AtanSeries.hi) = q11EdgeS002G006082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d1f8d13772ed269 : q11EdgeS002G006082F03AtanPositive.lo = N3.frac (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f14639ee4773dd89 : q11EdgeS002G006082F03AtanPositive.hi = N3.frac (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F03AtanPositive_exact : atanP q11EdgeS002G006082F03AtanMagnitude = q11EdgeS002G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082F03AtanMagnitude q11EdgeS002G006082F03AtanReduced q11EdgeS002G006082F03AtanShifted q11EdgeS002G006082F03AtanPositive
    q11EdgeS002G006082F03AtanReduced_exact q11EdgeS002G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03AtanMagnitude = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (1 : Int) * 63396915325000000000 < (2467161627073406658823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403764711748406658822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082F03AtanShifted.lo = N3.frac (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd63b8ff1ffb4a91
  have hBridge24 : q11EdgeS002G006082F03AtanShifted.hi = N3.frac (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41b4a05b3658e819
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3972092021093879268727987832524524823295888235942621268040116958333807491255399913904232524911026823589798031529655972513570127233827382535657582033945802022403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F03AtanShifted.hi) = N3.frac (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3972092020953260105228345989116184763384709952580082639379225911774151624465419063880540870418555568714842184925940378061643611811931683356036789845648926859773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F03AtanShifted.lo) = N3.frac (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082F03AtanPositive.lo = N3.frac (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d1f8d13772ed269
  have hBridge46 : q11EdgeS002G006082F03AtanPositive.hi = N3.frac (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f14639ee4773dd89
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F03AtanShifted.hi) = q11EdgeS002G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F03AtanShifted.lo) = q11EdgeS002G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082F03AtanValue_exact : atanI q11EdgeS002G006082F03AtanArgument = q11EdgeS002G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082F03AtanArgument q11EdgeS002G006082F03AtanMagnitude q11EdgeS002G006082F03AtanPositive q11EdgeS002G006082F03AtanValue
    q11EdgeS002G006082F03AtanMagnitude_exact q11EdgeS002G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03AtanArgument = N3.frac (2467161627073406658823) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (0 : Int) * 63396915325000000000 ≤ (2467161627073406658823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2467161627073406658823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F03AtanPositive.lo = N3.frac (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d1f8d13772ed269
  have hBridge10 : q11EdgeS002G006082F03AtanPositive.hi = N3.frac (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f14639ee4773dd89
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698861666092 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2601611024133897271972245621674792701894726767691184962706527560463476971063151040827957680761165749698033491674189983777403523414542214718257364802111944640112748749737951232 rfl
  have hInt13 : (4556512952833710880655391076789881814964990257016605700599618443515717593372504754771289508385516051695540206211959688009823512479118595775610635109492027944175442350970218057 : Int) * 1099511627776 < ((1698861666092 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 347386574519736938722636976197191374337246051589012106138969633054329966117820265666380345415241305479200322056328884194800303007645935883486305703156893759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082F03AtanPositive.lo) = N3.frac (1698861666092) 1099511627776 := root129_rdn_cert (1698861666092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698861666094 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2601611041408557723168097242127338785063104276768278230120571349490972011235047646063344115101687747131534434129592066064749687917748407466804636066752489145878453218101428223 rfl
  have hInt17 : (4556512952836392978362618857511733132302781272395540408667333999265554397709155886712535991925723719943613928939500727391314359042237889700043889200028430946227243894414530999 : Int) * 1099511627776 ≤ (1698861666094 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 347386557245076487526785355744645291168868542511918838724925844026834925945923660430993911074719308045699379600926801907454138504439743134939034438516349254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082F03AtanPositive.hi) = N3.frac (1698861666094) 1099511627776 := root129_rup_cert (1698861666094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082F03AtanValue.lo = N3.frac (424715416523) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G006082F03AtanValue.hi = N3.frac (849430833047) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698861666092 : Int) * 274877906944 = (424715416523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082F03AtanPositive.lo) = q11EdgeS002G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698861666094 : Int) * 549755813888 = (849430833047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082F03AtanPositive.hi) = q11EdgeS002G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082F03 : EV := ⟨⟨((5277260229215 : Rat) / 1099511627776), ((2638630114611 : Rat) / 549755813888)⟩, ⟨((975520955673 : Rat) / 549755813888), ((1951041911347 : Rat) / 1099511627776)⟩, ⟨((424715416523 : Rat) / 274877906944), ((849430833047 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082F03AtU_exact : edge q11EdgeS002G006082F03U q11EdgeS002G006082Y = q11EdgeS002G006082F03 := by
  refine q11Edge082_exact q11EdgeS002G006082F03U q11EdgeS002G006082Y q11EdgeS002G006082F03LogArgument q11EdgeS002G006082F03AtanArgument q11EdgeS002G006082F03LogValue q11EdgeS002G006082F03AtanValue q11EdgeS002G006082F03
    q11EdgeS002G006082F03LogArgument_exact q11EdgeS002G006082F03AtanArgument_exact q11EdgeS002G006082F03LogValue_exact q11EdgeS002G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F03U = N3.frac (7401484881220219976469) (1255518204436151405000) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (1255518204436151405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255518204436151404999 rfl
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (7401484881220219976469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401484881220219976469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082F03LogValue.lo = N3.frac (975520955673) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G006082F03LogValue.hi = N3.frac (1951041911347) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975520955673 : Int) * (549755813888 : Int) = (975520955673 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) = N3.frac (975520955673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951041911347 : Int) * (1099511627776 : Int) = (1951041911347 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) = N3.frac (1951041911347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082F03AtanValue.lo = N3.frac (424715416523) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G006082F03AtanValue.hi = N3.frac (849430833047) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975520955673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425765141785 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (425765141785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138045686466199357557233942528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7401484881220219976469 : Int) * (425765141785 : Int) * (138045686466199357557233942528000 : Int) = (630258851974452168418042629731433 : Int) * 1255518204436151405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (630258851974452168418042629731433) (138045686466199357557233942528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (424715416523 : Int) * (1078481925517182480915890176 : Int) = (252427943423725658577890625 : Int) * 251103640887230281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.lo) = N3.frac (252427943423725658577890625) (1078481925517182480915890176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138045686466199357557233942528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138045686466199357557233942528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((630258851974452168418042629731433 : Int) * 1078481925517182480915890176 + (252427943423725658577890625 : Int) * 138045686466199357557233942528000) * (138045686466199357557233942528000 : Int) = (662569628732689052716012629731433 : Int) * 138045686466199357557233942528000 * 1078481925517182480915890176 := rfl
  have hBridge57 : ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.lo)) = N3.frac (662569628732689052716012629731433) (138045686466199357557233942528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951041911347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851530283571 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (851530283571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7401484881220219976469 : Int) * (851530283571 : Int) * (1380456864661993575572339425280000 : Int) = (6302588519751923169061646517290799 : Int) * 1255518204436151405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (6302588519751923169061646517290799) (1380456864661993575572339425280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (126880226531433233048928256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (849430833047 : Int) * (126880226531433233048928256 : Int) = (29697405108708568425703125 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.hi) = N3.frac (29697405108708568425703125) (126880226531433233048928256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (126880226531433233048928256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6302588519751923169061646517290799 : Int) * 126880226531433233048928256 + (29697405108708568425703125 : Int) * 1380456864661993575572339425280000) * (1380456864661993575572339425280000 : Int) = (6625696287334672393533296517290799 : Int) * 1380456864661993575572339425280000 * 126880226531433233048928256 := rfl
  have hBridge77 : ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.hi)) = N3.frac (6625696287334672393533296517290799) (1380456864661993575572339425280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138045686466199357557233942528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5277260229215 : Int) * 138045686466199357557233942528000 ≤ (662569628732689052716012629731433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61675321064382349490854987563008 rfl
  have hInt80 : (662569628732689052716012629731433 : Int) * 1099511627776 < ((5277260229215 : Int)+1) * 138045686466199357557233942528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76370365401817008066378954964991 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.lo))) = N3.frac (5277260229215) 1099511627776 := root129_rdn_cert (5277260229215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380456864661993575572339425280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5277260229222 : Int)-1) * 1380456864661993575572339425280000 < (6625696287334672393533296517290799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890264585771568061329935930753023 rfl
  have hInt84 : (6625696287334672393533296517290799 : Int) * 1099511627776 ≤ (5277260229222 : Int) * 1380456864661993575572339425280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490192278890425514242403494526976 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.hi))) = N3.frac (5277260229222) 1099511627776 := root129_rup_cert (5277260229222 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082F03.g.lo = N3.frac (5277260229215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5277260229215 : Int) * 1099511627776 = (5277260229215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.lo))) = q11EdgeS002G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082F03.g.hi = N3.frac (2638630114611) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5277260229222 : Int) * 549755813888 = (2638630114611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F03AtanValue.hi))) = q11EdgeS002G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082F03.l.lo = N3.frac (975520955673) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975520955673 : Int) * 549755813888 = (975520955673 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.lo) = q11EdgeS002G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082F03.l.hi = N3.frac (1951041911347) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951041911347 : Int) * 1099511627776 = (1951041911347 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F03LogValue.hi) = q11EdgeS002G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082F03.a.lo = N3.frac (424715416523) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424715416523 : Int) * 274877906944 = (424715416523 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G006082F03AtanValue.lo = q11EdgeS002G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082F03.a.hi = N3.frac (849430833047) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849430833047 : Int) * 549755813888 = (849430833047 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082F03AtanValue.hi = q11EdgeS002G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082F03_exact : edge (q11EdgeS002G006082X + frequencyEdge 3) q11EdgeS002G006082Y = q11EdgeS002G006082F03 := by
  rw [q11EdgeS002G006082F03U_exact]
  exact q11EdgeS002G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
