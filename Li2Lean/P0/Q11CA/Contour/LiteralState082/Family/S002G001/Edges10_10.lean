/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082F01U : Rat := ((19558440329210358455581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082F01LogArgument : Rat := ((383046203944783605337229921732132423550047561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082F01AtanArgument : Rat := ((1029391596274229392399 : Rat) / 37719471650000000000)
theorem q11EdgeS002G001082F01U_exact : q11EdgeS002G001082X + frequencyEdge 1 = q11EdgeS002G001082F01U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 2 + (3 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (19558440329210358455581 : Int) * 5019588331019675845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G001082X + frequencyEdge 1) = N3.frac (19558440329210358455581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082F01U = N3.frac (19558440329210358455581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19558440329210358455581 : Int) * 5019588331019675845000 = (19558440329210358455581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X + frequencyEdge 1) = q11EdgeS002G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082F01LogArgument_exact : q11EdgeS002G001082F01U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082F01LogArgument := by
  have hBridge1 : q11EdgeS002G001082F01U = N3.frac (19558440329210358455581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19558440329210358455581 : Int) * (19558440329210358455581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (382532588111282194843407421732132423550047561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082F01U * q11EdgeS002G001082F01U) = N3.frac (382532588111282194843407421732132423550047561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01U ^ 2) = (q11EdgeS002G001082F01U * q11EdgeS002G001082F01U) := pow_two q11EdgeS002G001082F01U
  have hBridge8 : (q11EdgeS002G001082F01U ^ 2) = N3.frac (382532588111282194843407421732132423550047561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((382532588111282194843407421732132423550047561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082F01U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082F01LogArgument = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 = (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082F01U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082F01AtanArgument_exact : q11EdgeS002G001082F01U / q11EdgeS002G001082Y = q11EdgeS002G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G001082F01U = N3.frac (19558440329210358455581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19558440329210358455581 : Int) * 1003917666203935169 * (37719471650000000000 : Int) = (1029391596274229392399 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082F01U / q11EdgeS002G001082Y) = N3.frac (1029391596274229392399) (37719471650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082F01AtanArgument = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hInt10 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029391596274229392399 : Int) * 37719471650000000000 = (1029391596274229392399 : Int) * 37719471650000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082F01U / q11EdgeS002G001082Y) = q11EdgeS002G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082F01LogK : Int := 4
def q11EdgeS002G001082F01LogDown : Rat := ((1044707721477 : Rat) / 1099511627776)
def q11EdgeS002G001082F01LogUp : Rat := ((522353860739 : Rat) / 549755813888)
def q11EdgeS002G001082F01LogY : Rat := ((-54803906299 : Rat) / 2144219349253)
theorem q11EdgeS002G001082F01LogK_exact : logRed q11EdgeS002G001082F01LogArgument = q11EdgeS002G001082F01LogK := by
  have hBridge1 : q11EdgeS002G001082F01LogArgument = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12344807352724092527288382201288120395050041 : Int) * 383046203944783605337229921732132423550047561 + (-187671911575948134508095063529848313684977221 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082F01LogArgument.num = (383046203944783605337229921732132423550047561 : Int) ∧ q11EdgeS002G001082F01LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (12344807352724092527288382201288120395050041) (-187671911575948134508095063529848313684977221) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383046203944783605337229921732132423550047561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383046203944783605337229921732132423550047561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383046203944783605337229921732132423550047561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403140272206542317518872264462023424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383046203944783605337229921732132423550047561 : Int) * 1 * (403140272206542317518872264462023424400000000 : Int) = (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082F01LogArgument / pow2z (4 : Int)) = N3.frac (383046203944783605337229921732132423550047561) (403140272206542317518872264462023424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (403140272206542317518872264462023424400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403140272206542317518872264462023424399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383046203944783605337229921732132423550047561 : Int) * 3 ≤ (4 : Int) * 403140272206542317518872264462023424400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463422476991818454063799292651696426949857317 rfl
  have hBridge42 : (q11EdgeS002G001082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (403140272206542317518872264462023424400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403140272206542317518872264462023424399999999 rfl
  have hInt45 : (2 : Int) * 403140272206542317518872264462023424400000000 ≤ (383046203944783605337229921732132423550047561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342858067421266180973945236272350421850142683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383046203944783605337229921732132423550047561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G001082F01LogDown_exact : rdn (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK) = q11EdgeS002G001082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogArgument = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (403140272206542317518872264462023424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383046203944783605337229921732132423550047561 : Int) * 1 * (403140272206542317518872264462023424400000000 : Int) = (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK) = N3.frac (383046203944783605337229921732132423550047561) (403140272206542317518872264462023424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (403140272206542317518872264462023424400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044707721477 : Int) * 403140272206542317518872264462023424400000000 ≤ (383046203944783605337229921732132423550047561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232318660695529305738145559175704558528654336 rfl
  have hInt18 : (383046203944783605337229921732132423550047561 : Int) * 1099511627776 < ((1044707721477 : Int)+1) * 403140272206542317518872264462023424400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170821611511013011780726705286318865871345663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK)) = N3.frac (1044707721477) 1099511627776 := root129_rdn_cert (1044707721477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F01LogDown = N3.frac (1044707721477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044707721477 : Int) * 1099511627776 = (1044707721477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK)) = q11EdgeS002G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F01LogUp_exact : rup (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK) = q11EdgeS002G001082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogArgument = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (403140272206542317518872264462023424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383046203944783605337229921732132423550047561 : Int) * 1 * (403140272206542317518872264462023424400000000 : Int) = (383046203944783605337229921732132423550047561 : Int) * 25196267012908894844929516528876464025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK) = N3.frac (383046203944783605337229921732132423550047561) (403140272206542317518872264462023424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (403140272206542317518872264462023424400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044707721478 : Int)-1) * 403140272206542317518872264462023424400000000 < (383046203944783605337229921732132423550047561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232318660695529305738145559175704558528654335 rfl
  have hInt18 : (383046203944783605337229921732132423550047561 : Int) * 1099511627776 ≤ (1044707721478 : Int) * 403140272206542317518872264462023424400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170821611511013011780726705286318865871345664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK)) = N3.frac (1044707721478) 1099511627776 := root129_rup_cert (1044707721478 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F01LogUp = N3.frac (522353860739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044707721478 : Int) * 549755813888 = (522353860739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082F01LogArgument / pow2z q11EdgeS002G001082F01LogK)) = q11EdgeS002G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F01LogY_exact : logCoordinate q11EdgeS002G001082F01LogDown = q11EdgeS002G001082F01LogY := by
  have hBridge1 : q11EdgeS002G001082F01LogDown = N3.frac (1044707721477) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044707721477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54803906299 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082F01LogDown - (1 : Rat)) = N3.frac (-54803906299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044707721477 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144219349253 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082F01LogDown + (1 : Rat)) = N3.frac (2144219349253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54803906299 : Int) * 1099511627776 * (2144219349253 : Int) = (-54803906299 : Int) * 1099511627776 * (2144219349253 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082F01LogDown - (1 : Rat)) / (q11EdgeS002G001082F01LogDown + (1 : Rat))) = N3.frac (-54803906299) (2144219349253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082F01LogDown = ((q11EdgeS002G001082F01LogDown - (1 : Rat)) / (q11EdgeS002G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082F01LogDown = N3.frac (-54803906299) (2144219349253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt23 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54803906299 : Int) * 2144219349253 = (-54803906299 : Int) * 2144219349253 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082F01LogDown = q11EdgeS002G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082F01LogH0 : Rat := ((7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412 : Rat) / 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785)
def q11EdgeS002G001082F01LogH1 : Rat := ((516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827 : Rat) / 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865)
def q11EdgeS002G001082F01LogH2 : Rat := ((67383133349977894388439713557861150158137167909406597908662741978669087679072 : Rat) / 336758451091532330399254775535798489656839510699322473620322111798389100235985)
def q11EdgeS002G001082F01LogH3 : Rat := ((2093788257230699383284716281345355719261982382101375 : Rat) / 14649070784764934766137736704725737117619519193948133)
def q11EdgeS002G001082F01LogH4 : Rat := ((50601474008131212855134708 : Rat) / 455169985153384920374142891)
def q11EdgeS002G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F01LogP1 : Rat := ((3003468145629571877401 : Rat) / 4597676617710958791658009)
def q11EdgeS002G001082F01LogP2 : Rat := ((9020820901811539182919858531104219774514801 : Rat) / 21138630281046081913618667683586922247647213844081)
def q11EdgeS002G001082F01LogP3 : Rat := ((27093748226020385880170795791354344656186897431548737159431912201 : Rat) / 97188586173602404155629083848715292830256713044537510424335385800400894729)
def q11EdgeS002G001082F01LogP4 : Rat := ((81375209742559951048186439936110440307103467851672546959249097932634577964014968069601 : Rat) / 446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561)
def q11EdgeS002G001082F01LogP5 : Rat := ((244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001 : Rat) / 2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049)
def q11EdgeS002G001082F01LogP6 : Rat := ((734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401 : Rat) / 9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441)
theorem q11EdgeS002G001082F01LogH6_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 6 0 = q11EdgeS002G001082F01LogH6 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082F01LogH5_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 5 1 = q11EdgeS002G001082F01LogH5 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4597676617710958791658009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH6)) = q11EdgeS002G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 5 0 q11EdgeS002G001082F01LogH6 q11EdgeS002G001082F01LogH5 q11EdgeS002G001082F01LogH6_exact hBridge32
theorem q11EdgeS002G001082F01LogH4_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 4 2 = q11EdgeS002G001082F01LogH4 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH4 = N3.frac (50601474008131212855134708) (455169985153384920374142891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50574442794820546708238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (1 : Int) * (50574442794820546708238099 : Int) = (3003468145629571877401 : Int) * 4597676617710958791658009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH5) = N3.frac (3003468145629571877401) (50574442794820546708238099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50574442794820546708238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455169985153384920374142891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50574442794820546708238099 + (3003468145629571877401 : Int) * 9) * (455169985153384920374142891 : Int) = (50601474008131212855134708 : Int) * 9 * 50574442794820546708238099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH5)) = N3.frac (50601474008131212855134708) (455169985153384920374142891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455169985153384920374142891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455169985153384920374142891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50601474008131212855134708 : Int) * 455169985153384920374142891 = (50601474008131212855134708 : Int) * 455169985153384920374142891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH5)) = q11EdgeS002G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 4 1 q11EdgeS002G001082F01LogH5 q11EdgeS002G001082F01LogH4 q11EdgeS002G001082F01LogH5_exact hBridge32
theorem q11EdgeS002G001082F01LogH3_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 3 3 = q11EdgeS002G001082F01LogH3 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH3 = N3.frac (2093788257230699383284716281345355719261982382101375) (14649070784764934766137736704725737117619519193948133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH4 = N3.frac (50601474008131212855134708) (455169985153384920374142891) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455169985153384920374142891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2092724397823562109448248100675105302517074170564019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (50601474008131212855134708 : Int) * (2092724397823562109448248100675105302517074170564019 : Int) = (151979915305324833781168667178630963558315933908 : Int) * 4597676617710958791658009 * 455169985153384920374142891 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH4) = N3.frac (151979915305324833781168667178630963558315933908) (2092724397823562109448248100675105302517074170564019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2092724397823562109448248100675105302517074170564019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14649070784764934766137736704725737117619519193948133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2092724397823562109448248100675105302517074170564019 + (151979915305324833781168667178630963558315933908 : Int) * 7) * (14649070784764934766137736704725737117619519193948133 : Int) = (2093788257230699383284716281345355719261982382101375 : Int) * 7 * 2092724397823562109448248100675105302517074170564019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH4)) = N3.frac (2093788257230699383284716281345355719261982382101375) (14649070784764934766137736704725737117619519193948133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14649070784764934766137736704725737117619519193948133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14649070784764934766137736704725737117619519193948133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2093788257230699383284716281345355719261982382101375 : Int) * 14649070784764934766137736704725737117619519193948133 = (2093788257230699383284716281345355719261982382101375 : Int) * 14649070784764934766137736704725737117619519193948133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH4)) = q11EdgeS002G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 3 2 q11EdgeS002G001082F01LogH4 q11EdgeS002G001082F01LogH3 q11EdgeS002G001082F01LogH4_exact hBridge32
theorem q11EdgeS002G001082F01LogH2_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 2 4 = q11EdgeS002G001082F01LogH2 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH2 = N3.frac (67383133349977894388439713557861150158137167909406597908662741978669087679072) (336758451091532330399254775535798489656839510699322473620322111798389100235985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH3 = N3.frac (2093788257230699383284716281345355719261982382101375) (14649070784764934766137736704725737117619519193948133) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14649070784764934766137736704725737117619519193948133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67351690218306466079850955107159697931367902139864494724064422359677820047197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (2093788257230699383284716281345355719261982382101375 : Int) * (67351690218306466079850955107159697931367902139864494724064422359677820047197 : Int) = (6288626334285661717751690140290445353853153908420636919663923798253526375 : Int) * 4597676617710958791658009 * 14649070784764934766137736704725737117619519193948133 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH3) = N3.frac (6288626334285661717751690140290445353853153908420636919663923798253526375) (67351690218306466079850955107159697931367902139864494724064422359677820047197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67351690218306466079850955107159697931367902139864494724064422359677820047197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336758451091532330399254775535798489656839510699322473620322111798389100235985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67351690218306466079850955107159697931367902139864494724064422359677820047197 + (6288626334285661717751690140290445353853153908420636919663923798253526375 : Int) * 5) * (336758451091532330399254775535798489656839510699322473620322111798389100235985 : Int) = (67383133349977894388439713557861150158137167909406597908662741978669087679072 : Int) * 5 * 67351690218306466079850955107159697931367902139864494724064422359677820047197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH3)) = N3.frac (67383133349977894388439713557861150158137167909406597908662741978669087679072) (336758451091532330399254775535798489656839510699322473620322111798389100235985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336758451091532330399254775535798489656839510699322473620322111798389100235985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336758451091532330399254775535798489656839510699322473620322111798389100235985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67383133349977894388439713557861150158137167909406597908662741978669087679072 : Int) * 336758451091532330399254775535798489656839510699322473620322111798389100235985 = (67383133349977894388439713557861150158137167909406597908662741978669087679072 : Int) * 336758451091532330399254775535798489656839510699322473620322111798389100235985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH3)) = q11EdgeS002G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 2 3 q11EdgeS002G001082F01LogH3 q11EdgeS002G001082F01LogH2 q11EdgeS002G001082F01LogH3_exact hBridge32
theorem q11EdgeS002G001082F01LogH1_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 1 5 = q11EdgeS002G001082F01LogH1 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH1 = N3.frac (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827) (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH2 = N3.frac (67383133349977894388439713557861150158137167909406597908662741978669087679072) (336758451091532330399254775535798489656839510699322473620322111798389100235985) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336758451091532330399254775535798489656839510699322473620322111798389100235985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (67383133349977894388439713557861150158137167909406597908662741978669087679072 : Int) * (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) = (202383094569368268018160453275939472048756013903558547509094447214499997129155886186877236817451872 : Int) * 4597676617710958791658009 * 336758451091532330399254775535798489656839510699322473620322111798389100235985 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH2) = N3.frac (202383094569368268018160453275939472048756013903558547509094447214499997129155886186877236817451872) (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 + (202383094569368268018160453275939472048756013903558547509094447214499997129155886186877236817451872 : Int) * 3) * (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) = (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827 : Int) * 3 * 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH2)) = N3.frac (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827) (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827 : Int) * 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 = (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827 : Int) * 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH2)) = q11EdgeS002G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 1 4 q11EdgeS002G001082F01LogH2 q11EdgeS002G001082F01LogH1 q11EdgeS002G001082F01LogH2_exact hBridge32
theorem q11EdgeS002G001082F01LogH0_exact : hsum (q11EdgeS002G001082F01LogY ^ 2) 0 6 = q11EdgeS002G001082F01LogH0 := by
  have hBridge1 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt2 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge6 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge8 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F01LogH0 = N3.frac (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412) (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F01LogH1 = N3.frac (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827) (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865) := rfl
  have hInt19 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3003468145629571877401 : Int) * (516304535227935269482961661556235666814968182509098260712570257575046989197742989011668518487255869827 : Int) * (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) = (1550704225001184711568167919809715987239256201449719431475443572461495196035216648033647048999778056169171115374641659079627 : Int) * 4597676617710958791658009 * 1548306456400097703644830503308879182028758279485584106495183489383497467601841499376444923751315253865 := rfl
  have hBridge23 : ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH1) = N3.frac (1550704225001184711568167919809715987239256201449719431475443572461495196035216648033647048999778056169171115374641659079627) (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 + (1550704225001184711568167919809715987239256201449719431475443572461495196035216648033647048999778056169171115374641659079627 : Int) * 1) * (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) = (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412 : Int) * 1 * 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH1)) = N3.frac (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412) (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412 : Int) * 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 = (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412 : Int) * 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F01LogY ^ 2) * q11EdgeS002G001082F01LogH1)) = q11EdgeS002G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 0 5 q11EdgeS002G001082F01LogH1 q11EdgeS002G001082F01LogH0 q11EdgeS002G001082F01LogH1_exact hBridge32
theorem q11EdgeS002G001082F01LogP0_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F01LogP0 := by
  have hBridge1 : q11EdgeS002G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082F01LogP1_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F01LogP1 := by
  have hBridge1 : q11EdgeS002G001082F01LogP1 = N3.frac (3003468145629571877401) (4597676617710958791658009) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3003468145629571877401 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 1 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP0 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3003468145629571877401 : Int) * 4597676617710958791658009 = (3003468145629571877401 : Int) * 4597676617710958791658009 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP0 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 0 q11EdgeS002G001082F01LogP0 q11EdgeS002G001082F01LogP1 q11EdgeS002G001082F01LogP0_exact hBridge19
theorem q11EdgeS002G001082F01LogP2_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F01LogP2 := by
  have hBridge1 : q11EdgeS002G001082F01LogP2 = N3.frac (9020820901811539182919858531104219774514801) (21138630281046081913618667683586922247647213844081) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP1 = N3.frac (3003468145629571877401) (4597676617710958791658009) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21138630281046081913618667683586922247647213844081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3003468145629571877401 : Int) * (3003468145629571877401 : Int) * (21138630281046081913618667683586922247647213844081 : Int) = (9020820901811539182919858531104219774514801 : Int) * 4597676617710958791658009 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP1 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (9020820901811539182919858531104219774514801) (21138630281046081913618667683586922247647213844081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21138630281046081913618667683586922247647213844081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21138630281046081913618667683586922247647213844081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9020820901811539182919858531104219774514801 : Int) * 21138630281046081913618667683586922247647213844081 = (9020820901811539182919858531104219774514801 : Int) * 21138630281046081913618667683586922247647213844081 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP1 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 1 q11EdgeS002G001082F01LogP1 q11EdgeS002G001082F01LogP2 q11EdgeS002G001082F01LogP1_exact hBridge19
theorem q11EdgeS002G001082F01LogP3_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F01LogP3 := by
  have hBridge1 : q11EdgeS002G001082F01LogP3 = N3.frac (27093748226020385880170795791354344656186897431548737159431912201) (97188586173602404155629083848715292830256713044537510424335385800400894729) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP2 = N3.frac (9020820901811539182919858531104219774514801) (21138630281046081913618667683586922247647213844081) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (21138630281046081913618667683586922247647213844081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97188586173602404155629083848715292830256713044537510424335385800400894729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9020820901811539182919858531104219774514801 : Int) * (3003468145629571877401 : Int) * (97188586173602404155629083848715292830256713044537510424335385800400894729 : Int) = (27093748226020385880170795791354344656186897431548737159431912201 : Int) * 21138630281046081913618667683586922247647213844081 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP2 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (27093748226020385880170795791354344656186897431548737159431912201) (97188586173602404155629083848715292830256713044537510424335385800400894729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97188586173602404155629083848715292830256713044537510424335385800400894729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97188586173602404155629083848715292830256713044537510424335385800400894729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27093748226020385880170795791354344656186897431548737159431912201 : Int) * 97188586173602404155629083848715292830256713044537510424335385800400894729 = (27093748226020385880170795791354344656186897431548737159431912201 : Int) * 97188586173602404155629083848715292830256713044537510424335385800400894729 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP2 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 2 q11EdgeS002G001082F01LogP2 q11EdgeS002G001082F01LogP3 q11EdgeS002G001082F01LogP2_exact hBridge19
theorem q11EdgeS002G001082F01LogP4_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F01LogP4 := by
  have hBridge1 : q11EdgeS002G001082F01LogP4 = N3.frac (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601) (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP3 = N3.frac (27093748226020385880170795791354344656186897431548737159431912201) (97188586173602404155629083848715292830256713044537510424335385800400894729) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (97188586173602404155629083848715292830256713044537510424335385800400894729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27093748226020385880170795791354344656186897431548737159431912201 : Int) * (3003468145629571877401 : Int) * (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 : Int) = (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601 : Int) * 97188586173602404155629083848715292830256713044537510424335385800400894729 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP3 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601) (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601 : Int) * 446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 = (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601 : Int) * 446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP3 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 3 q11EdgeS002G001082F01LogP3 q11EdgeS002G001082F01LogP4 q11EdgeS002G001082F01LogP3_exact hBridge19
theorem q11EdgeS002G001082F01LogP5_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F01LogP5 := by
  have hBridge1 : q11EdgeS002G001082F01LogP5 = N3.frac (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001) (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP4 = N3.frac (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601) (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81375209742559951048186439936110440307103467851672546959249097932634577964014968069601 : Int) * (3003468145629571877401 : Int) * (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 : Int) = (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001 : Int) * 446841690158758356030254113509056040989540629000168573303083258119335488485379942099984104978734561 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP4 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001) (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001 : Int) * 2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 = (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001 : Int) * 2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP4 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 4 q11EdgeS002G001082F01LogP4 q11EdgeS002G001082F01LogP5 q11EdgeS002G001082F01LogP4_exact hBridge19
theorem q11EdgeS002G001082F01LogP6_exact : (q11EdgeS002G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F01LogP6 := by
  have hBridge1 : q11EdgeS002G001082F01LogP6 = N3.frac (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401) (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441) := rfl
  have hBridge2 : q11EdgeS002G001082F01LogP5 = N3.frac (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001) (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049) := rfl
  have hBridge3 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hInt4 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge8 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge10 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge9.trans hBridge8
  have hInt11 : (2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244407850305704007297510946642264937471156855309349953014856412347679099267102371975132954027388770406987001 : Int) * (3003468145629571877401 : Int) * (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 : Int) = (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401 : Int) * 2054433590661368339371353574812742228456491220954697844248662377278971043502956310362716765786232244075626782131427900749049 * 4597676617710958791658009 := rfl
  have hBridge15 : (q11EdgeS002G001082F01LogP5 * (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401) (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401 : Int) * 9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 = (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401 : Int) * 9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 := rfl
  have hBridge19 : (q11EdgeS002G001082F01LogP5 * (q11EdgeS002G001082F01LogY ^ 2)) = q11EdgeS002G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01LogY ^ 2) 5 q11EdgeS002G001082F01LogP5 q11EdgeS002G001082F01LogP6 q11EdgeS002G001082F01LogP5_exact hBridge19
def q11EdgeS002G001082F01LogPositive : QI := ⟨((2992276661309 : Rat) / 1099511627776), ((2992276661311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F01LogPositive_exact : logPos q11EdgeS002G001082F01LogArgument q11EdgeS002G001082F01LogK = q11EdgeS002G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082F01LogArgument q11EdgeS002G001082F01LogK q11EdgeS002G001082F01LogDown q11EdgeS002G001082F01LogUp q11EdgeS002G001082F01LogY q11EdgeS002G001082F01LogH0 q11EdgeS002G001082F01LogP6 q11EdgeS002G001082F01LogPositive
    q11EdgeS002G001082F01LogDown_exact q11EdgeS002G001082F01LogUp_exact q11EdgeS002G001082F01LogY_exact q11EdgeS002G001082F01LogH0_exact q11EdgeS002G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01LogDown = N3.frac (1044707721477) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F01LogUp = N3.frac (522353860739) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082F01LogY = N3.frac (-54803906299) (2144219349253) := rfl
  have hBridge7 : q11EdgeS002G001082F01LogH0 = N3.frac (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412) (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785) := rfl
  have hBridge8 : q11EdgeS002G001082F01LogP6 = N3.frac (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401) (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044707721477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044707721476 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144219349253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144219349252 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54803906299 : Int) * 1 < (0 : Int) * 2144219349253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54803906298 rfl
  have hBridge16 : q11EdgeS002G001082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082F01LogY) = N3.frac (54803906299) (2144219349253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54803906299) (2144219349253))
  have hInt18 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54803906299 : Int) * (7120163095866642480633308304645961537588981336809477749753090580844096160933778832054847240498294503778215971200772317754534412 : Int) * (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) = (-390212751139473228708360750506195822474784499557366378212593746578239330331160439455923505797027250054368049563072408618652557997619061188 : Int) * 2144219349253 * 7118612391641641295921740136726151821601742080608028030321615137271634665737743615406813593449294725722046800085397676095454785 := rfl
  have hBridge22 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0) = N3.frac (-390212751139473228708360750506195822474784499557366378212593746578239330331160439455923505797027250054368049563072408618652557997619061188) (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-390212751139473228708360750506195822474784499557366378212593746578239330331160439455923505797027250054368049563072408618652557997619061188 : Int) * (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) = (-780425502278946457416721501012391644949568999114732756425187493156478660662320878911847011594054500108736099126144817237305115995238122376 : Int) * 1 * 15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) = N3.frac (-780425502278946457416721501012391644949568999114732756425187493156478660662320878911847011594054500108736099126144817237305115995238122376) (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20253483919488919972039403925023418740260131580327287714224755408854360742052493059092600027889573811614844731649558929844849022033502426439396688964018015719573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54803906299 : Int) * (734071192934982806885426309682140421376955945038558799221826710783713130897206549151930843042656331801710315091414902067372664401 : Int) * (20253483919488919972039403925023418740260131580327287714224755408854360742052493059092600027889573811614844731649558929844849022033502426439396688964018015719573 : Int) = (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 2144219349253 * 9445621282423740402310023928078536654626681948996225190358876122469672333447293203551086343354860271222216772856076902378638858990963612983739983441 := rfl
  have hBridge32 : ((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) = N3.frac (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899) (20253483919488919972039403925023418740260131580327287714224755408854360742052493059092600027889573811614844731649558929844849022033502426439396688964018015719573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144219349253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54803906299 : Int) * (-54803906299 : Int) * (4597676617710958791658009 : Int) = (3003468145629571877401 : Int) * 2144219349253 * 2144219349253 := rfl
  have hBridge37 : (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) = N3.frac (3003468145629571877401) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082F01LogY ^ 2) = (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogY) := pow_two q11EdgeS002G001082F01LogY
  have hBridge39 : (q11EdgeS002G001082F01LogY ^ 2) = N3.frac (3003468145629571877401) (4597676617710958791658009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4597676617710958791658009 - (3003468145629571877401 : Int) * 1) * (4597676617710958791658009 : Int) = (4594673149565329219780608 : Int) * 1 * 4597676617710958791658009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2)) = N3.frac (4594673149565329219780608) (4597676617710958791658009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20253483919488919972039403925023418740260131580327287714224755408854360742052493059092600027889573811614844731649558929844849022033502426439396688964018015719573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4597676617710958791658009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20240253172994945921369130563008678581270782546709935777127429888597257685194284793479254087328958295332184214460206668354923260573223093481090279391973527781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4594673149565329219780608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 4597676617710958791658009 * (20240253172994945921369130563008678581270782546709935777127429888597257685194284793479254087328958295332184214460206668354923260573223093481090279391973527781376 : Int) = (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 20253483919488919972039403925023418740260131580327287714224755408854360742052493059092600027889573811614844731649558929844849022033502426439396688964018015719573 * (4594673149565329219780608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))) = N3.frac (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899) (20240253172994945921369130563008678581270782546709935777127429888597257685194284793479254087328958295332184214460206668354923260573223093481090279391973527781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20240253172994945921369130563008678581270782546709935777127429888597257685194284793479254087328958295332184214460206668354923260573223093481090279391973527781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * (10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 : Int) = (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 1 * 20240253172994945921369130563008678581270782546709935777127429888597257685194284793479254087328958295332184214460206668354923260573223093481090279391973527781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2)))) = N3.frac (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899) (10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G001082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G001082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522353860739 : Int) * 1099511627776 - (1044707721477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044707721477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044707721477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044707721477 : Int) = (1 : Int) * 1099511627776 * (1044707721477 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) / q11EdgeS002G001082F01LogDown) = N3.frac (1) (1044707721477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-780425502278946457416721501012391644949568999114732756425187493156478660662320878911847011594054500108736099126144817237305115995238122376 : Int) * 10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 - (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605) * (238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360 : Int) = (-12196598981486771892790210136086419492164812990561649402632453048358988582294512765613386644793370319140673688941805760485714221552799196456549390970543322862737 : Int) * 15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 * 10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) = N3.frac (-12196598981486771892790210136086419492164812990561649402632453048358988582294512765613386644793370319140673688941805760485714221552799196456549390970543322862737) (238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12196598981486771892790210136086419492164812990561649402632453048358988582294512765613386644793370319140673688941805760485714221552799196456549390970543322862737 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360) * (22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000 : Int) = (61911860410885139638261274348433758198782805087118933300109868777434823337735601460408860136957787429530112558716917255356452892024654231143805707369823419449919424937569180223 : Int) * 238545840967440434073279038778316568993548508586224243087573280829896251289789785066005494600662722766415028241852435734183024142470129316027135435691116577423360 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogK : Rat) * L2.lo)) = N3.frac (61911860410885139638261274348433758198782805087118933300109868777434823337735601460408860136957787429530112558716917255356452892024654231143805707369823419449919424937569180223) (22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-780425502278946457416721501012391644949568999114732756425187493156478660662320878911847011594054500108736099126144817237305115995238122376 : Int) * 10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 + (40229968874403948547724915504489380126903070169744170374554945173405987280986429520571555837037813668119985956211667912232552884946376961899 : Int) * 15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605) * (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) = (-85376192870407403236255581224051633424404468817450050376549158182497343852458457452069730710828070492196102396370161812920404185319743964159103284761498862612489 : Int) * 15263866429990182075918165238786320504781767952212492133743796961940498748863740790188153348208121240439532310234322389865114533003785025605 * 10120126586497472960684565281504339290635391273354967888563714944298628842597142396739627043664479147666092107230103334177461630286611546740545139695986763890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) = N3.frac (-85376192870407403236255581224051633424404468817450050376549158182497343852458457452069730710828070492196102396370161812920404185319743964159103284761498862612489) (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044707721477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-85376192870407403236255581224051633424404468817450050376549158182497343852458457452069730710828070492196102396370161812920404185319743964159103284761498862612489 : Int) * 1044707721477 + (1 : Int) * 1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520) * (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) = (-85376192868809041462484729125195309550931584342321074407712561286629321214880739233115400894957184303891358023236977960717938886761176862705801784926058158878729 : Int) * 1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 * 1044707721477 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) / q11EdgeS002G001082F01LogDown)) = N3.frac (-85376192868809041462484729125195309550931584342321074407712561286629321214880739233115400894957184303891358023236977960717938886761176862705801784926058158878729) (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-85376192868809041462484729125195309550931584342321074407712561286629321214880739233115400894957184303891358023236977960717938886761176862705801784926058158878729 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520) * (159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000 : Int) = (433383022876348409126929073920948725666194479329067317736554562732126492481316959817494684747949213574545786198998902755434707431260619561038634640372114758789777713473597442119 : Int) * 1669820886772083038512953271448215982954839560103569701613012965809273759028528495462038462204639059364905197692967050139281168997290905212189948049837816041963520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) / q11EdgeS002G001082F01LogDown)) + ((q11EdgeS002G001082F01LogK : Rat) * L2.hi)) = N3.frac (433383022876348409126929073920948725666194479329067317736554562732126492481316959817494684747949213574545786198998902755434707431260619561038634640372114758789777713473597442119) (159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992276661309 : Int) * 22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000 ≤ (61911860410885139638261274348433758198782805087118933300109868777434823337735601460408860136957787429530112558716917255356452892024654231143805707369823419449919424937569180223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6432311498504904764244325654288240751480073457674650940352786667693004514973602433482108745334651459735299561529953247023649844722745403410221755289788401148536523600636674048 rfl
  have hInt115 : (61911860410885139638261274348433758198782805087118933300109868777434823337735601460408860136957787429530112558716917255356452892024654231143805707369823419449919424937569180223 : Int) * 1099511627776 < ((2992276661309 : Int)+1) * 22749504181617778212860015752631813907008028849241661366231277544965386513689974314308690509859344746247771095452540944498350538489354068377221625870811136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16317192683112873448615690098343573155527955391567010425878490877272381998716371880826581764524693286512471533922587697474700693766608664966999870581022734851463476399363325951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogK : Rat) * L2.lo))) = N3.frac (2992276661309) 1099511627776 := root129_rdn_cert (2992276661309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992276661311 : Int)-1) * 159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000 < (433383022876348409126929073920948725666194479329067317736554562732126492481316959817494684747949213574545786198998902755434707431260619561038634640372114758789777713473597442119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53380032840015964168647360011882347876592288272320760625304501180677109654309712525587950081925398794005643548758263440932142328048528457599592914883660410562450782811632697343 rfl
  have hInt119 : (433383022876348409126929073920948725666194479329067317736554562732126492481316959817494684747949213574545786198998902755434707431260619561038634640372114758789777713473597442119 : Int) * 1099511627776 ≤ (2992276661311 : Int) * 159246529271324447490020110268422697349056201944691629563618942814757705595829820200160833569015413223734397668167786611488453769425478478640551381095677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105866496431308483321372750256540349472463913672370868938314441634080595941520107674572883487090014429728754119409523170556311441376950021040958466212017541437549217188367302656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) / q11EdgeS002G001082F01LogDown)) + ((q11EdgeS002G001082F01LogK : Rat) * L2.hi))) = N3.frac (2992276661311) 1099511627776 := root129_rup_cert (2992276661311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082F01LogPositive.lo = N3.frac (2992276661309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G001082F01LogPositive.hi = N3.frac (2992276661311) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992276661309 : Int) * 1099511627776 = (2992276661309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogK : Rat) * L2.lo))) = q11EdgeS002G001082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992276661311 : Int) * 1099511627776 = (2992276661311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082F01LogY * q11EdgeS002G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F01LogY) * q11EdgeS002G001082F01LogP6) / ((1 : Rat) - (q11EdgeS002G001082F01LogY ^ 2))))) + ((q11EdgeS002G001082F01LogUp - q11EdgeS002G001082F01LogDown) / q11EdgeS002G001082F01LogDown)) + ((q11EdgeS002G001082F01LogK : Rat) * L2.hi))) = q11EdgeS002G001082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082F01LogValue : QI := ⟨((2992276661309 : Rat) / 1099511627776), ((2992276661311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F01LogValue_exact : logI q11EdgeS002G001082F01LogArgument = q11EdgeS002G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082F01LogArgument q11EdgeS002G001082F01LogK q11EdgeS002G001082F01LogPositive q11EdgeS002G001082F01LogValue q11EdgeS002G001082F01LogK_exact q11EdgeS002G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01LogArgument = N3.frac (383046203944783605337229921732132423550047561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (383046203944783605337229921732132423550047561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383046203944783605337229921732132423550047560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F01LogPositive.lo = N3.frac (2992276661309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082F01LogPositive.hi = N3.frac (2992276661311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082F01LogValue.lo = N3.frac (2992276661309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082F01LogValue.hi = N3.frac (2992276661311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992276661309 : Int) * 1099511627776 = (2992276661309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082F01LogPositive.lo = q11EdgeS002G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992276661311 : Int) * 1099511627776 = (2992276661311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082F01LogPositive.hi = q11EdgeS002G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082F01AtanMagnitude : Rat := ((1029391596274229392399 : Rat) / 37719471650000000000)
def q11EdgeS002G001082F01AtanReduced : Rat := ((37719471650000000000 : Rat) / 1029391596274229392399)
def q11EdgeS002G001082F01AtanRatio : Rat := ((37719471650000000000 : Rat) / 1029391596274229392399)
def q11EdgeS002G001082F01AtanDown : Rat := ((10072211057 : Rat) / 274877906944)
def q11EdgeS002G001082F01AtanUp : Rat := ((40288844229 : Rat) / 1099511627776)
def q11EdgeS002G001082F01AtanIndex : Nat := 0
theorem q11EdgeS002G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082F01AtanArgument = q11EdgeS002G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082F01AtanArgument = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37719471650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37719471649999999999 rfl
  have hInt5 : (0 : Int) * 37719471650000000000 ≤ (1029391596274229392399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029391596274229392399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082F01AtanMagnitude = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hInt8 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1029391596274229392399 : Int) * 37719471650000000000 = (1029391596274229392399 : Int) * 37719471650000000000 := rfl
  have hBridge11 : q11EdgeS002G001082F01AtanArgument = q11EdgeS002G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082F01AtanMagnitude = q11EdgeS002G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G001082F01AtanMagnitude = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37719471650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37719471649999999999 rfl
  have hInt5 : (1 : Int) * 37719471650000000000 < (1029391596274229392399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991672124624229392398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37719471650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37719471650000000000 * (1029391596274229392399 : Int) = (37719471650000000000 : Int) * 1 * (1029391596274229392399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082F01AtanMagnitude) = N3.frac (37719471650000000000) (1029391596274229392399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082F01AtanReduced = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hInt14 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37719471650000000000 : Int) * 1029391596274229392399 = (37719471650000000000 : Int) * 1029391596274229392399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082F01AtanMagnitude) = q11EdgeS002G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082F01AtanIndex_exact : atIdx q11EdgeS002G001082F01AtanReduced = q11EdgeS002G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G001082F01AtanReduced = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1029391596274229392399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029391596274229392398 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37719471650000000000 : Int) * 8 < (1 : Int) * 1029391596274229392399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727635823074229392398 rfl
  have hBridge13 : q11EdgeS002G001082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082F01AtanIndex]
theorem q11EdgeS002G001082F01AtanRatio_exact : (q11EdgeS002G001082F01AtanReduced - (q11EdgeS002G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082F01AtanReduced * ((q11EdgeS002G001082F01AtanIndex : Rat) / 4)) = q11EdgeS002G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G001082F01AtanReduced = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37719471650000000000 : Int) * 1 - (0 : Int) * 1029391596274229392399) * (1029391596274229392399 : Int) = (37719471650000000000 : Int) * 1029391596274229392399 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082F01AtanReduced - ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (37719471650000000000) (1029391596274229392399) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37719471650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1029391596274229392399 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082F01AtanReduced * ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082F01AtanReduced * ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37719471650000000000 : Int) * 1 * (1029391596274229392399 : Int) = (37719471650000000000 : Int) * 1029391596274229392399 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F01AtanReduced - ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F01AtanReduced * ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37719471650000000000) (1029391596274229392399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082F01AtanRatio = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hInt35 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1029391596274229392399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37719471650000000000 : Int) * 1029391596274229392399 = (37719471650000000000 : Int) * 1029391596274229392399 := rfl
  have hBridge38 : ((q11EdgeS002G001082F01AtanReduced - ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F01AtanReduced * ((q11EdgeS002G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082F01AtanDown_exact : rdn q11EdgeS002G001082F01AtanRatio = q11EdgeS002G001082F01AtanDown := by
  have hBridge1 : q11EdgeS002G001082F01AtanRatio = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hInt2 : 0 < (1029391596274229392399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40288844228 : Int) * 1029391596274229392399 ≤ (37719471650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837491389297601777028 rfl
  have hInt4 : (37719471650000000000 : Int) * 1099511627776 < ((40288844228 : Int)+1) * 1029391596274229392399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191900206976627615370 rfl
  have hBridge5 : (rdn q11EdgeS002G001082F01AtanRatio) = N3.frac (40288844228) 1099511627776 := root129_rdn_cert (40288844228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40288844228 : Int) * 274877906944 = (10072211057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082F01AtanRatio) = q11EdgeS002G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082F01AtanUp_exact : rup q11EdgeS002G001082F01AtanRatio = q11EdgeS002G001082F01AtanUp := by
  have hBridge1 : q11EdgeS002G001082F01AtanRatio = N3.frac (37719471650000000000) (1029391596274229392399) := rfl
  have hInt2 : 0 < (1029391596274229392399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40288844229 : Int)-1) * 1029391596274229392399 < (37719471650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837491389297601777027 rfl
  have hInt4 : (37719471650000000000 : Int) * 1099511627776 ≤ (40288844229 : Int) * 1029391596274229392399 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191900206976627615371 rfl
  have hBridge5 : (rup q11EdgeS002G001082F01AtanRatio) = N3.frac (40288844229) 1099511627776 := root129_rup_cert (40288844229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F01AtanUp = N3.frac (40288844229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40288844229 : Int) * 1099511627776 = (40288844229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082F01AtanRatio) = q11EdgeS002G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082F01AtanH0 : Rat := ((8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G001082F01AtanH1 : Rat := ((37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G001082F01AtanH2 : Rat := ((298645496631860908477795639429484952269709229675892372960582142734836453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G001082F01AtanH3 : Rat := ((564600506404417579076348014616538740702749888639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G001082F01AtanH4 : Rat := ((830223456064866780095255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F01AtanP1 : Rat := ((101449435576753057249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G001082F01AtanP2 : Rat := ((10291987978841768917511497676068271448001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G001082F01AtanP3 : Rat := ((1044116371416224943049049594434876737607467549116392879609249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G001082F01AtanP4 : Rat := ((105925016556623479643273390428227654679059529486270889519817993681964153246896001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G001082F01AtanP5 : Rat := ((10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G001082F01AtanP6 : Rat := ((1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G001082F01AtanH6_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 6 0 = q11EdgeS002G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082F01AtanH5_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 5 1 = q11EdgeS002G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-101449435576753057249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH6)) = q11EdgeS002G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 5 0 q11EdgeS002G001082F01AtanH6 q11EdgeS002G001082F01AtanH5 q11EdgeS002G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_239b041fc25bb5a6 : q11EdgeS002G001082F01AtanH4 = N3.frac (830223456064866780095255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanH4_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 4 2 = q11EdgeS002G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH4 = N3.frac (830223456064866780095255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_239b041fc25bb5a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-101449435576753057249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-101449435576753057249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH5) = N3.frac (-101449435576753057249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-101449435576753057249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830223456064866780095255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH5)) = N3.frac (830223456064866780095255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830223456064866780095255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830223456064866780095255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH5)) = q11EdgeS002G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 4 1 q11EdgeS002G001082F01AtanH5 q11EdgeS002G001082F01AtanH4 q11EdgeS002G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b8b019b381d7ca39 : q11EdgeS002G001082F01AtanH3 = N3.frac (564600506404417579076348014616538740702749888639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanH3_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 3 3 = q11EdgeS002G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH3 = N3.frac (564600506404417579076348014616538740702749888639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b8b019b381d7ca39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH4 = N3.frac (830223456064866780095255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_239b041fc25bb5a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-101449435576753057249 : Int) * (830223456064866780095255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-84225701020361974676175612208761900688253495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH4) = N3.frac (-84225701020361974676175612208761900688253495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-84225701020361974676175612208761900688253495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564600506404417579076348014616538740702749888639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH4)) = N3.frac (564600506404417579076348014616538740702749888639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564600506404417579076348014616538740702749888639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564600506404417579076348014616538740702749888639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH4)) = q11EdgeS002G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 3 2 q11EdgeS002G001082F01AtanH4 q11EdgeS002G001082F01AtanH3 q11EdgeS002G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40ac63f920a12c85 : q11EdgeS002G001082F01AtanH2 = N3.frac (298645496631860908477795639429484952269709229675892372960582142734836453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanH2_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 2 4 = q11EdgeS002G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH2 = N3.frac (298645496631860908477795639429484952269709229675892372960582142734836453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40ac63f920a12c85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH3 = N3.frac (564600506404417579076348014616538740702749888639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b8b019b381d7ca39
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-101449435576753057249 : Int) * (564600506404417579076348014616538740702749888639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-57278402701077113094444771077742527915885536247498941978937541694111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH3) = N3.frac (-57278402701077113094444771077742527915885536247498941978937541694111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-57278402701077113094444771077742527915885536247498941978937541694111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298645496631860908477795639429484952269709229675892372960582142734836453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH3)) = N3.frac (298645496631860908477795639429484952269709229675892372960582142734836453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298645496631860908477795639429484952269709229675892372960582142734836453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298645496631860908477795639429484952269709229675892372960582142734836453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH3)) = q11EdgeS002G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 2 3 q11EdgeS002G001082F01AtanH3 q11EdgeS002G001082F01AtanH2 q11EdgeS002G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_850f375e53aa234e : q11EdgeS002G001082F01AtanH1 = N3.frac (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanH1_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 1 5 = q11EdgeS002G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH1 = N3.frac (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_850f375e53aa234e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH2 = N3.frac (298645496631860908477795639429484952269709229675892372960582142734836453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40ac63f920a12c85
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-101449435576753057249 : Int) * (298645496631860908477795639429484952269709229675892372960582142734836453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-30297417070841395379730788890284188621960265339900154189503979148835605163366273203761097797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH2) = N3.frac (-30297417070841395379730788890284188621960265339900154189503979148835605163366273203761097797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-30297417070841395379730788890284188621960265339900154189503979148835605163366273203761097797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH2)) = N3.frac (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH2)) = q11EdgeS002G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 1 4 q11EdgeS002G001082F01AtanH2 q11EdgeS002G001082F01AtanH1 q11EdgeS002G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e00085aaa6044991 : q11EdgeS002G001082F01AtanH0 = N3.frac (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanH0_exact : hsum (-q11EdgeS002G001082F01AtanDown ^ 2) 0 6 = q11EdgeS002G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge8 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (-101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F01AtanH0 = N3.frac (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e00085aaa6044991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F01AtanH1 = N3.frac (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_850f375e53aa234e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-101449435576753057249 : Int) * (37614127425590461478861145532915024227609175649606601757566371524920130814463096057065422410683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3815931997038219846882484074712934583769321852666844610410368514013257186282834561126617898998568056672019888191067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH1) = N3.frac (-3815931997038219846882484074712934583769321852666844610410368514013257186282834561126617898998568056672019888191067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3815931997038219846882484074712934583769321852666844610410368514013257186282834561126617898998568056672019888191067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH1)) = N3.frac (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F01AtanDown ^ 2)) * q11EdgeS002G001082F01AtanH1)) = q11EdgeS002G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F01AtanDown ^ 2) 0 5 q11EdgeS002G001082F01AtanH1 q11EdgeS002G001082F01AtanH0 q11EdgeS002G001082F01AtanH1_exact hBridge33
theorem q11EdgeS002G001082F01AtanP0_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_069aefae529ffee6 : q11EdgeS002G001082F01AtanP1 = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP1_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP1 = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_069aefae529ffee6
  have hBridge2 : q11EdgeS002G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP0 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101449435576753057249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (101449435576753057249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP0 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 0 q11EdgeS002G001082F01AtanP0 q11EdgeS002G001082F01AtanP1 q11EdgeS002G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e56d44db89ef71ce : q11EdgeS002G001082F01AtanP2 = N3.frac (10291987978841768917511497676068271448001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP2_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP2 = N3.frac (10291987978841768917511497676068271448001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e56d44db89ef71ce
  have hBridge2 : q11EdgeS002G001082F01AtanP1 = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_069aefae529ffee6
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101449435576753057249 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10291987978841768917511497676068271448001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP1 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (10291987978841768917511497676068271448001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10291987978841768917511497676068271448001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10291987978841768917511497676068271448001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP1 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 1 q11EdgeS002G001082F01AtanP1 q11EdgeS002G001082F01AtanP2 q11EdgeS002G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80f7e6684be0ce48 : q11EdgeS002G001082F01AtanP3 = N3.frac (1044116371416224943049049594434876737607467549116392879609249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP3_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP3 = N3.frac (1044116371416224943049049594434876737607467549116392879609249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_80f7e6684be0ce48
  have hBridge2 : q11EdgeS002G001082F01AtanP2 = N3.frac (10291987978841768917511497676068271448001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e56d44db89ef71ce
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10291987978841768917511497676068271448001 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1044116371416224943049049594434876737607467549116392879609249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP2 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (1044116371416224943049049594434876737607467549116392879609249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1044116371416224943049049594434876737607467549116392879609249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1044116371416224943049049594434876737607467549116392879609249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP2 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 2 q11EdgeS002G001082F01AtanP2 q11EdgeS002G001082F01AtanP3 q11EdgeS002G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_705dc05e43f04594 : q11EdgeS002G001082F01AtanP4 = N3.frac (105925016556623479643273390428227654679059529486270889519817993681964153246896001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP4_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP4 = N3.frac (105925016556623479643273390428227654679059529486270889519817993681964153246896001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_705dc05e43f04594
  have hBridge2 : q11EdgeS002G001082F01AtanP3 = N3.frac (1044116371416224943049049594434876737607467549116392879609249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_80f7e6684be0ce48
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1044116371416224943049049594434876737607467549116392879609249 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (105925016556623479643273390428227654679059529486270889519817993681964153246896001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP3 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (105925016556623479643273390428227654679059529486270889519817993681964153246896001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105925016556623479643273390428227654679059529486270889519817993681964153246896001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (105925016556623479643273390428227654679059529486270889519817993681964153246896001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP3 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 3 q11EdgeS002G001082F01AtanP3 q11EdgeS002G001082F01AtanP4 q11EdgeS002G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3c41c3e13ae8ea3 : q11EdgeS002G001082F01AtanP5 = N3.frac (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP5_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP5 = N3.frac (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3c41c3e13ae8ea3
  have hBridge2 : q11EdgeS002G001082F01AtanP4 = N3.frac (105925016556623479643273390428227654679059529486270889519817993681964153246896001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_705dc05e43f04594
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105925016556623479643273390428227654679059529486270889519817993681964153246896001 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP4 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP4 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 4 q11EdgeS002G001082F01AtanP4 q11EdgeS002G001082F01AtanP5 q11EdgeS002G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ac7b889d07b2a53 : q11EdgeS002G001082F01AtanP6 = N3.frac (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanP6_exact : (q11EdgeS002G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G001082F01AtanP6 = N3.frac (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0ac7b889d07b2a53
  have hBridge2 : q11EdgeS002G001082F01AtanP5 = N3.frac (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3c41c3e13ae8ea3
  have hBridge3 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10072211057 : Int) * (10072211057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (101449435576753057249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F01AtanDown ^ 2) = (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanDown) := pow_two q11EdgeS002G001082F01AtanDown
  have hBridge10 : (q11EdgeS002G001082F01AtanDown ^ 2) = N3.frac (101449435576753057249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10746033143127674655727621614312547465975608742464645530007154664614574467265206381582253496302161249 : Int) * (101449435576753057249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F01AtanP5 * (q11EdgeS002G001082F01AtanDown ^ 2)) = N3.frac (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F01AtanP5 * (q11EdgeS002G001082F01AtanDown ^ 2)) = q11EdgeS002G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F01AtanDown ^ 2) 5 q11EdgeS002G001082F01AtanP5 q11EdgeS002G001082F01AtanP6 q11EdgeS002G001082F01AtanP5_exact hBridge19
def q11EdgeS002G001082F01AtanSeries : QI := ⟨((84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Rat) / (45045 * 2 ^ 494)), ((84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G001082F01AtanShifted : QI := ⟨((84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Rat) / (45045 * 2 ^ 494)), ((84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G001082F01AtanPositive : QI := ⟨((67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Rat) / (859165191650390625 * 2 ^ 494)), ((67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G001082F01AtanValue : QI := ⟨((843418999503 : Rat) / 549755813888), ((52713687469 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_2480b96204a915b8 : q11EdgeS002G001082F01AtanSeries.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c31129e591896c04 : q11EdgeS002G001082F01AtanSeries.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanSeries_exact : atser q11EdgeS002G001082F01AtanRatio = q11EdgeS002G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082F01AtanRatio q11EdgeS002G001082F01AtanDown q11EdgeS002G001082F01AtanUp q11EdgeS002G001082F01AtanH0 q11EdgeS002G001082F01AtanP6 q11EdgeS002G001082F01AtanSeries
    q11EdgeS002G001082F01AtanDown_exact q11EdgeS002G001082F01AtanUp_exact q11EdgeS002G001082F01AtanH0_exact q11EdgeS002G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01AtanDown = N3.frac (10072211057) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G001082F01AtanUp = N3.frac (40288844229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082F01AtanH0 = N3.frac (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e00085aaa6044991
  have hBridge7 : q11EdgeS002G001082F01AtanP6 = N3.frac (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0ac7b889d07b2a53
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10072211057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10072211057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10072211057 : Int) * (8529181034909641184562297137612638430078811713907506449417141921842950863953581838473275417924515975405513354262628773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (85907711526971590935050946934781467378382928726240307135118148070524799509420969728224912663425605798852551665565207609296943061 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) = N3.frac (85907711526971590935050946934781467378382928726240307135118148070524799509420969728224912663425605798852551665565207609296943061) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10072211057 : Int) * (1090178997059384195285353878296915168504121717126958945174837987409471494129528244808297275889138437945135131646926344001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) = N3.frac (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat)) = N3.frac (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((85907711526971590935050946934781467378382928726240307135118148070524799509420969728224912663425605798852551665565207609296943061 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) - ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat))) = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((85907711526971590935050946934781467378382928726240307135118148070524799509420969728224912663425605798852551665565207609296943061 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10980512948290699977364188603140021289198232909319982160375059974969305569697744977551934667553559680874698432333322142111457819057 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84383041087281021348604167152017348120775918494914476456017808150973916587535842337583381676564825250141672500060881463767428876041374781549602330631353 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) + ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat))) = N3.frac (84383041087281021348604167152017348120775918494914476456017808150973916587535842337583381676564825250141672500060881463767428876041374781549602330631353) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40288844229 : Int) * 274877906944 - (10072211057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G001082F01AtanUp - q11EdgeS002G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((84383041087281021348604167152017348120775918494914476456017808150973916587535842337583381676564825250141672500060881463767428876041374781549602330631353 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) + ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F01AtanUp - q11EdgeS002G001082F01AtanDown)) = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082F01AtanSeries.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2480b96204a915b8
  have hBridge52 : q11EdgeS002G001082F01AtanSeries.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c31129e591896c04
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) - ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat))) = q11EdgeS002G001082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanH0) + ((q11EdgeS002G001082F01AtanDown * q11EdgeS002G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F01AtanUp - q11EdgeS002G001082F01AtanDown)) = q11EdgeS002G001082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_501d4f911e456071 : q11EdgeS002G001082F01AtanShifted.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21340db29562eed4 : q11EdgeS002G001082F01AtanShifted.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanShifted_exact : atanS q11EdgeS002G001082F01AtanReduced = q11EdgeS002G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082F01AtanReduced q11EdgeS002G001082F01AtanRatio q11EdgeS002G001082F01AtanIndex q11EdgeS002G001082F01AtanSeries q11EdgeS002G001082F01AtanShifted
    q11EdgeS002G001082F01AtanIndex_exact q11EdgeS002G001082F01AtanRatio_exact q11EdgeS002G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01AtanSeries.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2480b96204a915b8
  have hBridge5 : q11EdgeS002G001082F01AtanSeries.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c31129e591896c04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082F01AtanSeries.lo) = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082F01AtanSeries.hi) = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082F01AtanShifted.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_501d4f911e456071
  have hBridge17 : q11EdgeS002G001082F01AtanShifted.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21340db29562eed4
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082F01AtanSeries.lo) = q11EdgeS002G001082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082F01AtanSeries.hi) = q11EdgeS002G001082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14e6a2925629503b : q11EdgeS002G001082F01AtanPositive.lo = N3.frac (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3479771cbc012d3 : q11EdgeS002G001082F01AtanPositive.hi = N3.frac (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F01AtanPositive_exact : atanP q11EdgeS002G001082F01AtanMagnitude = q11EdgeS002G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082F01AtanMagnitude q11EdgeS002G001082F01AtanReduced q11EdgeS002G001082F01AtanShifted q11EdgeS002G001082F01AtanPositive
    q11EdgeS002G001082F01AtanReduced_exact q11EdgeS002G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01AtanMagnitude = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37719471650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37719471649999999999 rfl
  have hInt7 : (1 : Int) * 37719471650000000000 < (1029391596274229392399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991672124624229392398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082F01AtanShifted.lo = N3.frac (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_501d4f911e456071
  have hBridge24 : q11EdgeS002G001082F01AtanShifted.hi = N3.frac (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21340db29562eed4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (84383041089376410170101486344644182740060089006911902061916063640598219052949723728499734281763434906423367207944692522055701515082403013892702950120633 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F01AtanShifted.hi) = N3.frac (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (84383041087281021272509212420362797277642091475154128921874054089386440216136676711046094078559452555706765253914712875305768739971452336717199644566343 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F01AtanShifted.lo) = N3.frac (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082F01AtanPositive.lo = N3.frac (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e6a2925629503b
  have hBridge46 : q11EdgeS002G001082F01AtanPositive.hi = N3.frac (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3479771cbc012d3
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F01AtanShifted.hi) = q11EdgeS002G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F01AtanShifted.lo) = q11EdgeS002G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082F01AtanValue_exact : atanI q11EdgeS002G001082F01AtanArgument = q11EdgeS002G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082F01AtanArgument q11EdgeS002G001082F01AtanMagnitude q11EdgeS002G001082F01AtanPositive q11EdgeS002G001082F01AtanValue
    q11EdgeS002G001082F01AtanMagnitude_exact q11EdgeS002G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01AtanArgument = N3.frac (1029391596274229392399) (37719471650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37719471650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37719471649999999999 rfl
  have hInt7 : (0 : Int) * 37719471650000000000 ≤ (1029391596274229392399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029391596274229392399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F01AtanPositive.lo = N3.frac (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e6a2925629503b
  have hBridge10 : q11EdgeS002G001082F01AtanPositive.hi = N3.frac (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3479771cbc012d3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686837999006 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20925622868942440760896538162828156981816721702372181220712864164077711433392334692378202866971543860251009186962031889332558929879222009353145363611384978296052645888 rfl
  have hInt13 : (67416791664029621794475075946032034419158244861029655887757299898185695863502691449958704853941802287356755959591290540304996746072783220166535595350989380310430883563 : Int) * 1099511627776 < ((1686837999006 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23017865708865018633660976592182210593947529340235201745052987475398810433837772294596543511933142340028492098151643525769145465268759494278679941988615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G001082F01AtanPositive.lo) = N3.frac (1686837999006) 1099511627776 := root129_rdn_cert (1686837999006 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686837999008 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20925624706351189096590298800750855420934180746541815753809600516225871446610336593565005863783260975321572623376500686929764544413789048724877176106226466087675887615 rfl
  have hInt17 : (67416791664069588166185124541346482663213895241730629607121907773561921309001935575890112277944776826478576597652462447845051112375193155263122290116384782518531416341 : Int) * 1099511627776 ≤ (1686837999008 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23017863871456270297967215954259512154830070296065567211956251123250650420619770393409740515121425224957928661737174728171939850734192454906948129493773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G001082F01AtanPositive.hi) = N3.frac (1686837999008) 1099511627776 := root129_rup_cert (1686837999008 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082F01AtanValue.lo = N3.frac (843418999503) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G001082F01AtanValue.hi = N3.frac (52713687469) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686837999006 : Int) * 549755813888 = (843418999503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082F01AtanPositive.lo) = q11EdgeS002G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686837999008 : Int) * 34359738368 = (52713687469 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082F01AtanPositive.hi) = q11EdgeS002G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082F01 : EV := ⟨⟨((893131591027 : Rat) / 549755813888), ((1786263182059 : Rat) / 1099511627776)⟩, ⟨((2992276661309 : Rat) / 2199023255552), ((2992276661311 : Rat) / 2199023255552)⟩, ⟨((843418999503 : Rat) / 549755813888), ((52713687469 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G001082F01AtU_exact : edge q11EdgeS002G001082F01U q11EdgeS002G001082Y = q11EdgeS002G001082F01 := by
  refine q11Edge082_exact q11EdgeS002G001082F01U q11EdgeS002G001082Y q11EdgeS002G001082F01LogArgument q11EdgeS002G001082F01AtanArgument q11EdgeS002G001082F01LogValue q11EdgeS002G001082F01AtanValue q11EdgeS002G001082F01
    q11EdgeS002G001082F01LogArgument_exact q11EdgeS002G001082F01AtanArgument_exact q11EdgeS002G001082F01LogValue_exact q11EdgeS002G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F01U = N3.frac (19558440329210358455581) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (19558440329210358455581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19558440329210358455581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082F01LogValue.lo = N3.frac (2992276661309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082F01LogValue.hi = N3.frac (2992276661311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992276661309 : Int) * (2199023255552 : Int) = (2992276661309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) = N3.frac (2992276661309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992276661311 : Int) * (2199023255552 : Int) = (2992276661311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) = N3.frac (2992276661311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082F01AtanValue.lo = N3.frac (843418999503) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G001082F01AtanValue.hi = N3.frac (52713687469) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992276661309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793253405757 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (793253405757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19558440329210358455581 : Int) * (793253405757 : Int) * (11038191473209717804439636541440000 : Int) = (15514799402441177135372410854179817 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (15514799402441177135372410854179817) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (843418999503 : Int) * (4311793544222546017359233024 : Int) = (944457909024485436264140625 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.lo) = N3.frac (944457909024485436264140625) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15514799402441177135372410854179817 : Int) * 4311793544222546017359233024 + (944457909024485436264140625 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (17932611649543859852208610854179817 : Int) * 11038191473209717804439636541440000 * 4311793544222546017359233024 := rfl
  have hBridge57 : ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.lo)) = N3.frac (17932611649543859852208610854179817) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992276661311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793253405759 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (793253405759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19558440329210358455581 : Int) * (793253405759 : Int) * (11038191473209717804439636541440000 : Int) = (15514799402480294016030831571090979 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (15514799402480294016030831571090979) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269487096513909126084952064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (52713687469 : Int) * (269487096513909126084952064 : Int) = (59028619314100327067421875 : Int) * 1003917666203935169 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.hi) = N3.frac (59028619314100327067421875) (269487096513909126084952064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269487096513909126084952064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15514799402480294016030831571090979 : Int) * 269487096513909126084952064 + (59028619314100327067421875 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (17932611649585843412712431571090979 : Int) * 11038191473209717804439636541440000 * 269487096513909126084952064 := rfl
  have hBridge77 : ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.hi)) = N3.frac (17932611649585843412712431571090979) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1786263182054 : Int) * 11038191473209717804439636541440000 ≤ (17932611649543859852208610854179817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7909175774180852127162727758036992 rfl
  have hInt80 : (17932611649543859852208610854179817 : Int) * 1099511627776 < ((1786263182054 : Int)+1) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129015699028865677276908783403007 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.lo))) = N3.frac (1786263182054) 1099511627776 := root129_rdn_cert (1786263182054 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1786263182059 : Int)-1) * 11038191473209717804439636541440000 < (17932611649585843412712431571090979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9917822830730080027667202995912703 rfl
  have hInt84 : (17932611649585843412712431571090979 : Int) * 1099511627776 ≤ (1786263182059 : Int) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1120368642479637776772433545527296 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.hi))) = N3.frac (1786263182059) 1099511627776 := root129_rup_cert (1786263182059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082F01.g.lo = N3.frac (893131591027) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1786263182054 : Int) * 549755813888 = (893131591027 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.lo))) = q11EdgeS002G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082F01.g.hi = N3.frac (1786263182059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1786263182059 : Int) * 1099511627776 = (1786263182059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F01AtanValue.hi))) = q11EdgeS002G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082F01.l.lo = N3.frac (2992276661309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992276661309 : Int) * 2199023255552 = (2992276661309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.lo) = q11EdgeS002G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082F01.l.hi = N3.frac (2992276661311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992276661311 : Int) * 2199023255552 = (2992276661311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F01LogValue.hi) = q11EdgeS002G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082F01.a.lo = N3.frac (843418999503) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843418999503 : Int) * 549755813888 = (843418999503 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G001082F01AtanValue.lo = q11EdgeS002G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082F01.a.hi = N3.frac (52713687469) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52713687469 : Int) * 34359738368 = (52713687469 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G001082F01AtanValue.hi = q11EdgeS002G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082F01_exact : edge (q11EdgeS002G001082X + frequencyEdge 1) q11EdgeS002G001082Y = q11EdgeS002G001082F01 := by
  rw [q11EdgeS002G001082F01U_exact]
  exact q11EdgeS002G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
