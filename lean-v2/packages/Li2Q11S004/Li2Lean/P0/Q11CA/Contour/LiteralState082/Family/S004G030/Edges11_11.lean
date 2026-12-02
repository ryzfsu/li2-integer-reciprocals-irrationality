/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082F02U : Rat := ((27600777618148082616149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082F02LogArgument : Rat := ((796046215422085814668964837567369532075590201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082F02AtanArgument : Rat := ((27600777618148082616149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082F02U_exact : q11EdgeS004G030082X + frequencyEdge 2 = q11EdgeS004G030082F02U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 2 + (5 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (27600777618148082616149 : Int) * 6305973962953478005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G030082X + frequencyEdge 2) = N3.frac (27600777618148082616149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082F02U = N3.frac (27600777618148082616149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27600777618148082616149 : Int) * 6305973962953478005000 = (27600777618148082616149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X + frequencyEdge 2) = q11EdgeS004G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082F02LogArgument_exact : q11EdgeS004G030082F02U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082F02LogArgument := by
  have hBridge1 : q11EdgeS004G030082F02U = N3.frac (27600777618148082616149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27600777618148082616149 : Int) * (27600777618148082616149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (761802925126464144638862337567369532075590201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082F02U * q11EdgeS004G030082F02U) = N3.frac (761802925126464144638862337567369532075590201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02U ^ 2) = (q11EdgeS004G030082F02U * q11EdgeS004G030082F02U) := pow_two q11EdgeS004G030082F02U
  have hBridge8 : (q11EdgeS004G030082F02U ^ 2) = N3.frac (761802925126464144638862337567369532075590201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((761802925126464144638862337567369532075590201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082F02U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082F02LogArgument = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 = (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082F02U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082F02AtanArgument_exact : q11EdgeS004G030082F02U / q11EdgeS004G030082Y = q11EdgeS004G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G030082F02U = N3.frac (27600777618148082616149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27600777618148082616149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (27600777618148082616149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082F02U / q11EdgeS004G030082Y) = N3.frac (27600777618148082616149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082F02AtanArgument = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27600777618148082616149 : Int) * 5851776678550000000000 = (27600777618148082616149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082F02U / q11EdgeS004G030082Y) = q11EdgeS004G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082F02LogK : Int := 4
def q11EdgeS004G030082F02LogDown : Rat := ((687834228547 : Rat) / 549755813888)
def q11EdgeS004G030082F02LogUp : Rat := ((1375668457095 : Rat) / 1099511627776)
def q11EdgeS004G030082F02LogY : Rat := ((138078414659 : Rat) / 1237590042435)
theorem q11EdgeS004G030082F02LogK_exact : logRed q11EdgeS004G030082F02LogArgument = q11EdgeS004G030082F02LogK := by
  have hBridge1 : q11EdgeS004G030082F02LogArgument = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9708897256616789531456308098601260652449801 : Int) * 796046215422085814668964837567369532075590201 + (-194358635185893036533384535492426056074995344 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082F02LogArgument.num = (796046215422085814668964837567369532075590201 : Int) ∧ q11EdgeS004G030082F02LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (9708897256616789531456308098601260652449801) (-194358635185893036533384535492426056074995344) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 796046215422085814668964837567369532075590201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (796046215422085814668964837567369532075590201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 796046215422085814668964837567369532075590201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (796046215422085814668964837567369532075590201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082F02LogArgument / pow2z (5 : Int)) = N3.frac (796046215422085814668964837567369532075590201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1272489843886310156500753021632600960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272489843886310156500753021632600960799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (796046215422085814668964837567369532075590201 : Int) * 3 ≤ (4 : Int) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2701820729278983181996117573828295246973229397 rfl
  have hBridge42 : (q11EdgeS004G030082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1272489843886310156500753021632600960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272489843886310156500753021632600960799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (796046215422085814668964837567369532075590201 : Int) * 3 < (2 : Int) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156841041506362868994611530563093325373229396 rfl
  have hBridge46 : (q11EdgeS004G030082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 796046215422085814668964837567369532075590201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G030082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G030082F02LogDown_exact : rdn (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK) = q11EdgeS004G030082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogArgument = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636244921943155078250376510816300480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796046215422085814668964837567369532075590201 : Int) * 1 * (636244921943155078250376510816300480400000000 : Int) = (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK) = N3.frac (796046215422085814668964837567369532075590201) (636244921943155078250376510816300480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636244921943155078250376510816300480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375668457094 : Int) * 636244921943155078250376510816300480400000000 ≤ (796046215422085814668964837567369532075590201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229318116766295483366625937980637819825022976 rfl
  have hInt18 : (796046215422085814668964837567369532075590201 : Int) * 1099511627776 < ((1375668457094 : Int)+1) * 636244921943155078250376510816300480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406926805176859594883750572835662660574977023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK)) = N3.frac (1375668457094) 1099511627776 := root129_rdn_cert (1375668457094 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F02LogDown = N3.frac (687834228547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375668457094 : Int) * 549755813888 = (687834228547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK)) = q11EdgeS004G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F02LogUp_exact : rup (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK) = q11EdgeS004G030082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogArgument = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636244921943155078250376510816300480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796046215422085814668964837567369532075590201 : Int) * 1 * (636244921943155078250376510816300480400000000 : Int) = (796046215422085814668964837567369532075590201 : Int) * 39765307621447192390648531926018780025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK) = N3.frac (796046215422085814668964837567369532075590201) (636244921943155078250376510816300480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636244921943155078250376510816300480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375668457095 : Int)-1) * 636244921943155078250376510816300480400000000 < (796046215422085814668964837567369532075590201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229318116766295483366625937980637819825022975 rfl
  have hInt18 : (796046215422085814668964837567369532075590201 : Int) * 1099511627776 ≤ (1375668457095 : Int) * 636244921943155078250376510816300480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406926805176859594883750572835662660574977024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK)) = N3.frac (1375668457095) 1099511627776 := root129_rup_cert (1375668457095 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F02LogUp = N3.frac (1375668457095) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375668457095 : Int) * 1099511627776 = (1375668457095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082F02LogArgument / pow2z q11EdgeS004G030082F02LogK)) = q11EdgeS004G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F02LogY_exact : logCoordinate q11EdgeS004G030082F02LogDown = q11EdgeS004G030082F02LogY := by
  have hBridge1 : q11EdgeS004G030082F02LogDown = N3.frac (687834228547) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((687834228547 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (138078414659 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082F02LogDown - (1 : Rat)) = N3.frac (138078414659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((687834228547 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1237590042435 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082F02LogDown + (1 : Rat)) = N3.frac (1237590042435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138078414659 : Int) * 549755813888 * (1237590042435 : Int) = (138078414659 : Int) * 549755813888 * (1237590042435 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082F02LogDown - (1 : Rat)) / (q11EdgeS004G030082F02LogDown + (1 : Rat))) = N3.frac (138078414659) (1237590042435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082F02LogDown = ((q11EdgeS004G030082F02LogDown - (1 : Rat)) / (q11EdgeS004G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082F02LogDown = N3.frac (138078414659) (1237590042435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt23 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138078414659 : Int) * 1237590042435 = (138078414659 : Int) * 1237590042435 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082F02LogDown = q11EdgeS004G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082F02LogH0 : Rat := ((651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732 : Rat) / 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125)
def q11EdgeS004G030082F02LogH1 : Rat := ((142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447 : Rat) / 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125)
def q11EdgeS004G030082F02LogH2 : Rat := ((55829457733600812793648319080729614022353470149912947734417480198377311712 : Rat) / 276663306845754202723743070333214734826803273424693551349091241637551453125)
def q11EdgeS004G030082F02LogH3 : Rat := ((26057144711403171194190145653656438584793985671527 : Rat) / 180633355995435069133448903178908278043261220748125)
def q11EdgeS004G030082F02LogH4 : Rat := ((1891056786869955646977556 : Rat) / 16847920244476916108021475)
def q11EdgeS004G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F02LogP1 : Rat := ((19065648594742746086281 : Rat) / 1531629113134265100729225)
def q11EdgeS004G030082F02LogP2 : Rat := ((363498956338216048587756372426513742696410961 : Rat) / 2345887740200455443291544197128678935626769100625)
def q11EdgeS004G030082F02LogP3 : Rat := ((6930343366100163622412831036610082689556016353100659523227940126041 : Rat) / 3593029959035768866542117796535256296451990563957059108429756384903265625)
def q11EdgeS004G030082F02LogP4 : Rat := ((132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521 : Rat) / 5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625)
def q11EdgeS004G030082F02LogP5 : Rat := ((2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401 : Rat) / 8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625)
def q11EdgeS004G030082F02LogP6 : Rat := ((48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681 : Rat) / 12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625)
theorem q11EdgeS004G030082F02LogH6_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 6 0 = q11EdgeS004G030082F02LogH6 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082F02LogH5_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 5 1 = q11EdgeS004G030082F02LogH5 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1531629113134265100729225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH6)) = q11EdgeS004G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 5 0 q11EdgeS004G030082F02LogH6 q11EdgeS004G030082F02LogH5 q11EdgeS004G030082F02LogH6_exact hBridge32
theorem q11EdgeS004G030082F02LogH4_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 4 2 = q11EdgeS004G030082F02LogH4 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH4 = N3.frac (1891056786869955646977556) (16847920244476916108021475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (1 : Int) * (16847920244476916108021475 : Int) = (19065648594742746086281 : Int) * 1531629113134265100729225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH5) = N3.frac (19065648594742746086281) (16847920244476916108021475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16847920244476916108021475 + (19065648594742746086281 : Int) * 9) * (16847920244476916108021475 : Int) = (1891056786869955646977556 : Int) * 9 * 16847920244476916108021475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH5)) = N3.frac (1891056786869955646977556) (16847920244476916108021475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1891056786869955646977556 : Int) * 16847920244476916108021475 = (1891056786869955646977556 : Int) * 16847920244476916108021475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH5)) = q11EdgeS004G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 4 1 q11EdgeS004G030082F02LogH5 q11EdgeS004G030082F02LogH4 q11EdgeS004G030082F02LogH5_exact hBridge32
theorem q11EdgeS004G030082F02LogH3_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 3 3 = q11EdgeS004G030082F02LogH3 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH3 = N3.frac (26057144711403171194190145653656438584793985671527) (180633355995435069133448903178908278043261220748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH4 = N3.frac (1891056786869955646977556) (16847920244476916108021475) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16847920244476916108021475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25804765142205009876206986168415468291894460106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (1891056786869955646977556 : Int) * (25804765142205009876206986168415468291894460106875 : Int) = (36054224171165902569022783605852898985646509236 : Int) * 1531629113134265100729225 * 16847920244476916108021475 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH4) = N3.frac (36054224171165902569022783605852898985646509236) (25804765142205009876206986168415468291894460106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25804765142205009876206986168415468291894460106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180633355995435069133448903178908278043261220748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25804765142205009876206986168415468291894460106875 + (36054224171165902569022783605852898985646509236 : Int) * 7) * (180633355995435069133448903178908278043261220748125 : Int) = (26057144711403171194190145653656438584793985671527 : Int) * 7 * 25804765142205009876206986168415468291894460106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH4)) = N3.frac (26057144711403171194190145653656438584793985671527) (180633355995435069133448903178908278043261220748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180633355995435069133448903178908278043261220748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180633355995435069133448903178908278043261220748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26057144711403171194190145653656438584793985671527 : Int) * 180633355995435069133448903178908278043261220748125 = (26057144711403171194190145653656438584793985671527 : Int) * 180633355995435069133448903178908278043261220748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH4)) = q11EdgeS004G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 3 2 q11EdgeS004G030082F02LogH4 q11EdgeS004G030082F02LogH3 q11EdgeS004G030082F02LogH4_exact hBridge32
theorem q11EdgeS004G030082F02LogH2_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 2 4 = q11EdgeS004G030082F02LogH2 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH2 = N3.frac (55829457733600812793648319080729614022353470149912947734417480198377311712) (276663306845754202723743070333214734826803273424693551349091241637551453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH3 = N3.frac (26057144711403171194190145653656438584793985671527) (180633355995435069133448903178908278043261220748125) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180633355995435069133448903178908278043261220748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (26057144711403171194190145653656438584793985671527 : Int) * (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) = (496796364449972248899705014086667056992815464974237464599231870867021087 : Int) * 1531629113134265100729225 * 180633355995435069133448903178908278043261220748125 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH3) = N3.frac (496796364449972248899705014086667056992815464974237464599231870867021087) (276663306845754202723743070333214734826803273424693551349091241637551453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276663306845754202723743070333214734826803273424693551349091241637551453125 + (496796364449972248899705014086667056992815464974237464599231870867021087 : Int) * 5) * (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) = (55829457733600812793648319080729614022353470149912947734417480198377311712 : Int) * 5 * 276663306845754202723743070333214734826803273424693551349091241637551453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH3)) = N3.frac (55829457733600812793648319080729614022353470149912947734417480198377311712) (276663306845754202723743070333214734826803273424693551349091241637551453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55829457733600812793648319080729614022353470149912947734417480198377311712 : Int) * 276663306845754202723743070333214734826803273424693551349091241637551453125 = (55829457733600812793648319080729614022353470149912947734417480198377311712 : Int) * 276663306845754202723743070333214734826803273424693551349091241637551453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH3)) = q11EdgeS004G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 2 3 q11EdgeS004G030082F02LogH3 q11EdgeS004G030082F02LogH2 q11EdgeS004G030082F02LogH3_exact hBridge32
theorem q11EdgeS004G030082F02LogH1_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 1 5 = q11EdgeS004G030082F02LogH1 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH1 = N3.frac (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447) (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH2 = N3.frac (55829457733600812793648319080729614022353470149912947734417480198377311712) (276663306845754202723743070333214734826803273424693551349091241637551453125) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (276663306845754202723743070333214734826803273424693551349091241637551453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (55829457733600812793648319080729614022353470149912947734417480198377311712 : Int) * (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) = (1064424822383875874227300798824018781132152339235787539197739117035801923344091096689033983823072 : Int) * 1531629113134265100729225 * 276663306845754202723743070333214734826803273424693551349091241637551453125 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH2) = N3.frac (1064424822383875874227300798824018781132152339235787539197739117035801923344091096689033983823072) (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 + (1064424822383875874227300798824018781132152339235787539197739117035801923344091096689033983823072 : Int) * 3) * (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) = (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447 : Int) * 3 * 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH2)) = N3.frac (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447) (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447 : Int) * 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 = (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447 : Int) * 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH2)) = q11EdgeS004G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 1 4 q11EdgeS004G030082F02LogH2 q11EdgeS004G030082F02LogH1 q11EdgeS004G030082F02LogH2_exact hBridge32
theorem q11EdgeS004G030082F02LogH0_exact : hsum (q11EdgeS004G030082F02LogY ^ 2) 0 6 = q11EdgeS004G030082F02LogH0 := by
  have hBridge1 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt2 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge6 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge8 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F02LogH0 = N3.frac (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732) (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F02LogH1 = N3.frac (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447) (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125) := rfl
  have hInt19 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19065648594742746086281 : Int) * (142312949922702397239398785929849699759507004491799986052663742780287343620622723902394665952182447 : Int) * (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) = (2713288693707465755189964091389405937717985652233174823122478424491429424721488199524956396762884211456863394799715709607 : Int) * 1531629113134265100729225 * 423745575300955564095514455393077042935124556457692595540398010989754625091835898417116895905078125 := rfl
  have hBridge23 : ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH1) = N3.frac (2713288693707465755189964091389405937717985652233174823122478424491429424721488199524956396762884211456863394799715709607) (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 + (2713288693707465755189964091389405937717985652233174823122478424491429424721488199524956396762884211456863394799715709607 : Int) * 1) * (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) = (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732 : Int) * 1 * 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH1)) = N3.frac (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732) (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732 : Int) * 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 = (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732 : Int) * 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F02LogY ^ 2) * q11EdgeS004G030082F02LogH1)) = q11EdgeS004G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 0 5 q11EdgeS004G030082F02LogH1 q11EdgeS004G030082F02LogH0 q11EdgeS004G030082F02LogH1_exact hBridge32
theorem q11EdgeS004G030082F02LogP0_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F02LogP0 := by
  have hBridge1 : q11EdgeS004G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082F02LogP1_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F02LogP1 := by
  have hBridge1 : q11EdgeS004G030082F02LogP1 = N3.frac (19065648594742746086281) (1531629113134265100729225) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19065648594742746086281 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP0 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19065648594742746086281 : Int) * 1531629113134265100729225 = (19065648594742746086281 : Int) * 1531629113134265100729225 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP0 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 0 q11EdgeS004G030082F02LogP0 q11EdgeS004G030082F02LogP1 q11EdgeS004G030082F02LogP0_exact hBridge19
theorem q11EdgeS004G030082F02LogP2_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F02LogP2 := by
  have hBridge1 : q11EdgeS004G030082F02LogP2 = N3.frac (363498956338216048587756372426513742696410961) (2345887740200455443291544197128678935626769100625) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP1 = N3.frac (19065648594742746086281) (1531629113134265100729225) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2345887740200455443291544197128678935626769100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19065648594742746086281 : Int) * (19065648594742746086281 : Int) * (2345887740200455443291544197128678935626769100625 : Int) = (363498956338216048587756372426513742696410961 : Int) * 1531629113134265100729225 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP1 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (363498956338216048587756372426513742696410961) (2345887740200455443291544197128678935626769100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2345887740200455443291544197128678935626769100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2345887740200455443291544197128678935626769100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363498956338216048587756372426513742696410961 : Int) * 2345887740200455443291544197128678935626769100625 = (363498956338216048587756372426513742696410961 : Int) * 2345887740200455443291544197128678935626769100625 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP1 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 1 q11EdgeS004G030082F02LogP1 q11EdgeS004G030082F02LogP2 q11EdgeS004G030082F02LogP1_exact hBridge19
theorem q11EdgeS004G030082F02LogP3_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F02LogP3 := by
  have hBridge1 : q11EdgeS004G030082F02LogP3 = N3.frac (6930343366100163622412831036610082689556016353100659523227940126041) (3593029959035768866542117796535256296451990563957059108429756384903265625) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP2 = N3.frac (363498956338216048587756372426513742696410961) (2345887740200455443291544197128678935626769100625) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (2345887740200455443291544197128678935626769100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3593029959035768866542117796535256296451990563957059108429756384903265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363498956338216048587756372426513742696410961 : Int) * (19065648594742746086281 : Int) * (3593029959035768866542117796535256296451990563957059108429756384903265625 : Int) = (6930343366100163622412831036610082689556016353100659523227940126041 : Int) * 2345887740200455443291544197128678935626769100625 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP2 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (6930343366100163622412831036610082689556016353100659523227940126041) (3593029959035768866542117796535256296451990563957059108429756384903265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3593029959035768866542117796535256296451990563957059108429756384903265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3593029959035768866542117796535256296451990563957059108429756384903265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6930343366100163622412831036610082689556016353100659523227940126041 : Int) * 3593029959035768866542117796535256296451990563957059108429756384903265625 = (6930343366100163622412831036610082689556016353100659523227940126041 : Int) * 3593029959035768866542117796535256296451990563957059108429756384903265625 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP2 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 2 q11EdgeS004G030082F02LogP2 q11EdgeS004G030082F02LogP3 q11EdgeS004G030082F02LogP2_exact hBridge19
theorem q11EdgeS004G030082F02LogP4_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F02LogP4 := by
  have hBridge1 : q11EdgeS004G030082F02LogP4 = N3.frac (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521) (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP3 = N3.frac (6930343366100163622412831036610082689556016353100659523227940126041) (3593029959035768866542117796535256296451990563957059108429756384903265625) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (3593029959035768866542117796535256296451990563957059108429756384903265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6930343366100163622412831036610082689556016353100659523227940126041 : Int) * (19065648594742746086281 : Int) * (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 : Int) = (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521 : Int) * 3593029959035768866542117796535256296451990563957059108429756384903265625 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP3 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521) (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521 : Int) * 5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 = (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521 : Int) * 5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP3 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 3 q11EdgeS004G030082F02LogP3 q11EdgeS004G030082F02LogP4 q11EdgeS004G030082F02LogP3_exact hBridge19
theorem q11EdgeS004G030082F02LogP5_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F02LogP5 := by
  have hBridge1 : q11EdgeS004G030082F02LogP5 = N3.frac (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401) (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP4 = N3.frac (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521) (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132131491258972297242579527041085443662876868813826114239286236425687238376840350600943521 : Int) * (19065648594742746086281 : Int) * (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 : Int) = (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401 : Int) * 5503189289622799533707979940169831726430189044905098643381792350516293832361505174248271375390625 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP4 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401) (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401 : Int) * 8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 = (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401 : Int) * 8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP4 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 4 q11EdgeS004G030082F02LogP4 q11EdgeS004G030082F02LogP5 q11EdgeS004G030082F02LogP4_exact hBridge19
theorem q11EdgeS004G030082F02LogP6_exact : (q11EdgeS004G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F02LogP6 := by
  have hBridge1 : q11EdgeS004G030082F02LogP6 = N3.frac (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681) (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625) := rfl
  have hBridge2 : q11EdgeS004G030082F02LogP5 = N3.frac (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401) (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625) := rfl
  have hBridge3 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hInt4 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge8 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge10 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge9.trans hBridge8
  have hInt11 : (8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2519172580642888616815010271867181420983656805466166610187404222245459339483238331197511173666670160648673935401 : Int) * (19065648594742746086281 : Int) * (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 : Int) = (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681 : Int) * 8428844931074954818693164268182553723944627248872980920179500104305897460848615635215435426747613189000780498406728515625 * 1531629113134265100729225 := rfl
  have hBridge15 : (q11EdgeS004G030082F02LogP5 * (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681) (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681 : Int) * 12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 = (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681 : Int) * 12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 := rfl
  have hBridge19 : (q11EdgeS004G030082F02LogP5 * (q11EdgeS004G030082F02LogY ^ 2)) = q11EdgeS004G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02LogY ^ 2) 5 q11EdgeS004G030082F02LogP5 q11EdgeS004G030082F02LogP6 q11EdgeS004G030082F02LogP5_exact hBridge19
def q11EdgeS004G030082F02LogPositive : QI := ⟨((3294865130635 : Rat) / 1099511627776), ((1647432565319 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082F02LogPositive_exact : logPos q11EdgeS004G030082F02LogArgument q11EdgeS004G030082F02LogK = q11EdgeS004G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082F02LogArgument q11EdgeS004G030082F02LogK q11EdgeS004G030082F02LogDown q11EdgeS004G030082F02LogUp q11EdgeS004G030082F02LogY q11EdgeS004G030082F02LogH0 q11EdgeS004G030082F02LogP6 q11EdgeS004G030082F02LogPositive
    q11EdgeS004G030082F02LogDown_exact q11EdgeS004G030082F02LogUp_exact q11EdgeS004G030082F02LogY_exact q11EdgeS004G030082F02LogH0_exact q11EdgeS004G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02LogDown = N3.frac (687834228547) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082F02LogUp = N3.frac (1375668457095) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F02LogY = N3.frac (138078414659) (1237590042435) := rfl
  have hBridge7 : q11EdgeS004G030082F02LogH0 = N3.frac (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732) (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125) := rfl
  have hBridge8 : q11EdgeS004G030082F02LogP6 = N3.frac (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681) (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (687834228547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687834228546 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1237590042435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237590042434 rfl
  have hInt15 : (0 : Int) * 1237590042435 ≤ (138078414659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138078414659 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138078414659 : Int) * (651734348386478986794563612741446042681454283815452705676943986456045533910064892111113484256329099764516961772117811412732 : Int) * (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) = (89990445604021413127609939767066482436644456849821951326264555057794335108618985786516425581351677682453152302409334628846771688038388 : Int) * 1237590042435 * 649021059692771521039373648650056636743736298163219530853821508031554104485343403911588527859566215553060098377318095703125 := rfl
  have hBridge21 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0) = N3.frac (89990445604021413127609939767066482436644456849821951326264555057794335108618985786516425581351677682453152302409334628846771688038388) (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (89990445604021413127609939767066482436644456849821951326264555057794335108618985786516425581351677682453152302409334628846771688038388 : Int) * (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) = (179980891208042826255219879534132964873288913699643902652529110115588670217237971573032851162703355364906304604818669257693543376076776 : Int) * 1 * 803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) = N3.frac (179980891208042826255219879534132964873288913699643902652529110115588670217237971573032851162703355364906304604818669257693543376076776) (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15977119490194994958666376724170633522316363988127843773125241761208524447308781190083420457759349878051246970816245153862661377671518367074851145321044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138078414659 : Int) * (48029659172048546548216617726954039580524141268796758287612895603840380408738121217887029852014152861281830514717650577945586966333681 : Int) * (15977119490194994958666376724170633522316363988127843773125241761208524447308781190083420457759349878051246970816245153862661377671518367074851145321044921875 : Int) = (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 1237590042435 * 12909864286528578899171883368330192379725636401773174527816628021646841319601055109376002465589318959242153649734932431064248794398888789306640625 := rfl
  have hBridge31 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) = N3.frac (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779) (15977119490194994958666376724170633522316363988127843773125241761208524447308781190083420457759349878051246970816245153862661377671518367074851145321044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1237590042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (138078414659 : Int) * (138078414659 : Int) * (1531629113134265100729225 : Int) = (19065648594742746086281 : Int) * 1237590042435 * 1237590042435 := rfl
  have hBridge36 : (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) = N3.frac (19065648594742746086281) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082F02LogY ^ 2) = (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogY) := pow_two q11EdgeS004G030082F02LogY
  have hBridge38 : (q11EdgeS004G030082F02LogY ^ 2) = N3.frac (19065648594742746086281) (1531629113134265100729225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1531629113134265100729225 - (19065648594742746086281 : Int) * 1) * (1531629113134265100729225 : Int) = (1512563464539522354642944 : Int) * 1 * 1531629113134265100729225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2)) = N3.frac (1512563464539522354642944) (1531629113134265100729225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15977119490194994958666376724170633522316363988127843773125241761208524447308781190083420457759349878051246970816245153862661377671518367074851145321044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1531629113134265100729225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15778237043299660857227653198833065867070018114807354890750451211005529865470991237159710694039097667588034087660777359155345134229137990485436006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1512563464539522354642944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 1531629113134265100729225 * (15778237043299660857227653198833065867070018114807354890750451211005529865470991237159710694039097667588034087660777359155345134229137990485436006400000000000 : Int) = (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 15977119490194994958666376724170633522316363988127843773125241761208524447308781190083420457759349878051246970816245153862661377671518367074851145321044921875 * (1512563464539522354642944 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))) = N3.frac (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779) (15778237043299660857227653198833065867070018114807354890750451211005529865470991237159710694039097667588034087660777359155345134229137990485436006400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15778237043299660857227653198833065867070018114807354890750451211005529865470991237159710694039097667588034087660777359155345134229137990485436006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * (7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 : Int) = (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 1 * 15778237043299660857227653198833065867070018114807354890750451211005529865470991237159710694039097667588034087660777359155345134229137990485436006400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2)))) = N3.frac (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779) (7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G030082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G030082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G030082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1375668457095 : Int) * 549755813888 - (687834228547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375668457094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (687834228547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1375668457094 : Int) = (1 : Int) * 1099511627776 * (687834228547 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) / q11EdgeS004G030082F02LogDown) = N3.frac (1) (1375668457094) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((179980891208042826255219879534132964873288913699643902652529110115588670217237971573032851162703355364906304604818669257693543376076776 : Int) * 7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 - (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375) * (202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000 : Int) = (45372086725921134973366782336409749233663962712592003818069866763302551508825853813922741937628529035651583891573605450873837576965887170990206595235888813763 : Int) * 803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 * 7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) = N3.frac (45372086725921134973366782336409749233663962712592003818069866763302551508825853813922741937628529035651583891573605450873837576965887170990206595235888813763) (202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((45372086725921134973366782336409749233663962712592003818069866763302551508825853813922741937628529035651583891573605450873837576965887170990206595235888813763 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000) * (1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000 : Int) = (5925647462162399549795167990764599037673967984174447086190468544107242606862625562979120528321217768549283166093384261860366639882459824252006762941729281611986725291 : Int) * 202487375389012314334421549385024345294065232473361054431297457207904299940211054210216287240168420067379770791646642775826929222607270877896428748800000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogK : Rat) * L2.lo)) = N3.frac (5925647462162399549795167990764599037673967984174447086190468544107242606862625562979120528321217768549283166093384261860366639882459824252006762941729281611986725291) (1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((179980891208042826255219879534132964873288913699643902652529110115588670217237971573032851162703355364906304604818669257693543376076776 : Int) * 7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 + (6631859195088561832762917279456849918234710798672813168832008182462750238926042208464011395724321605116683900073743158807841757476567878075829779 : Int) * 803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375) * (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) = (27223252035756942247228797106294947392405648605036831383441042703581556757315364995712567262597808972379259440381757134646573835470813828724402247786268845451 : Int) * 803222000806385774785877929138644373532833985464268671745601751906686737489014567082490191181979732427004004144890376702723859912109375 * 7889118521649830428613826599416532933535009057403677445375225605502764932735495618579855347019548833794017043830388679577672567114568995242718003200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) = N3.frac (27223252035756942247228797106294947392405648605036831383441042703581556757315364995712567262597808972379259440381757134646573835470813828724402247786268845451) (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375668457094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27223252035756942247228797106294947392405648605036831383441042703581556757315364995712567262597808972379259440381757134646573835470813828724402247786268845451 : Int) * 1375668457094 + (1 : Int) * 121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000) * (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) = (27223252035845257440186009587079970550378094890709738390155061860617197557476120840352112983554913446116664638085662745016195662374962802610901964906268845451 : Int) * 121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 * 1375668457094 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) / q11EdgeS004G030082F02LogDown)) = N3.frac (27223252035845257440186009587079970550378094890709738390155061860617197557476120840352112983554913446116664638085662745016195662374962802610901964906268845451) (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27223252035845257440186009587079970550378094890709738390155061860617197557476120840352112983554913446116664638085662745016195662374962802610901964906268845451 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000) * (5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000 : Int) = (17776942386501484609182960509704331808558150484831866382009828403834019479905050636656963056684078235082919488149191051335670455101255568589944245753849612770537882367 : Int) * 121492425233407388600652929631014607176439139484016632658778474324742579964126632526129772344101052040427862474987985665496157533564362526737857249280000000000 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) / q11EdgeS004G030082F02LogDown)) + ((q11EdgeS004G030082F02LogK : Rat) * L2.hi)) = N3.frac (17776942386501484609182960509704331808558150484831866382009828403834019479905050636656963056684078235082919488149191051335670455101255568589944245753849612770537882367) (5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3294865130635 : Int) * 1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000 ≤ (5925647462162399549795167990764599037673967984174447086190468544107242606862625562979120528321217768549283166093384261860366639882459824252006762941729281611986725291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306198119996391002149535151352162807114172829930970411923277075028410584226899499439286547087338049065601595113538577205958178142854710772863541518629558011157282816 rfl
  have hInt114 : (5925647462162399549795167990764599037673967984174447086190468544107242606862625562979120528321217768549283166093384261860366639882459824252006762941729281611986725291 : Int) * 1099511627776 < ((3294865130635 : Int)+1) * 1977415775283323382172085443213128372012355785872666547180639230545940429103623576271643430079769727220505574137174245857684855689524129666957312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1671217655286932380022550291860965564898182955941696135257362155517529844876724076832356882992431678154903979023635668651726677546669418894093770481370441988842717183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogK : Rat) * L2.lo))) = N3.frac (3294865130635) 1099511627776 := root129_rdn_cert (3294865130635 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3294865130638 : Int)-1) * 5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000 < (17776942386501484609182960509704331808558150484831866382009828403834019479905050636656963056684078235082919488149191051335670455101255568589944245753849612770537882367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4761678619533165426285735854360704137050217288128463560231119369703553107377894434017644410347136445267863983957496605170990499264921398352660723641384216412177825791 rfl
  have hInt118 : (17776942386501484609182960509704331808558150484831866382009828403834019479905050636656963056684078235082919488149191051335670455101255568589944245753849612770537882367 : Int) * 1099511627776 ≤ (3294865130638 : Int) * 5932247325849970146516256329639385116037067357617999641541917691637821287310870728814930290239309181661516722411522737573054567068572389000871936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170568706316804720230520475278680978986850069489536081310798321934268179932976294797285879892172736393652738454026132402064067803650990648211212358615783587822174208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) / q11EdgeS004G030082F02LogDown)) + ((q11EdgeS004G030082F02LogK : Rat) * L2.hi))) = N3.frac (3294865130638) 1099511627776 := root129_rup_cert (3294865130638 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082F02LogPositive.lo = N3.frac (3294865130635) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G030082F02LogPositive.hi = N3.frac (1647432565319) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3294865130635 : Int) * 1099511627776 = (3294865130635 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogK : Rat) * L2.lo))) = q11EdgeS004G030082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3294865130638 : Int) * 549755813888 = (1647432565319 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F02LogY * q11EdgeS004G030082F02LogP6) / ((1 : Rat) - (q11EdgeS004G030082F02LogY ^ 2))))) + ((q11EdgeS004G030082F02LogUp - q11EdgeS004G030082F02LogDown) / q11EdgeS004G030082F02LogDown)) + ((q11EdgeS004G030082F02LogK : Rat) * L2.hi))) = q11EdgeS004G030082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082F02LogValue : QI := ⟨((3294865130635 : Rat) / 1099511627776), ((1647432565319 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082F02LogValue_exact : logI q11EdgeS004G030082F02LogArgument = q11EdgeS004G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082F02LogArgument q11EdgeS004G030082F02LogK q11EdgeS004G030082F02LogPositive q11EdgeS004G030082F02LogValue q11EdgeS004G030082F02LogK_exact q11EdgeS004G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02LogArgument = N3.frac (796046215422085814668964837567369532075590201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (796046215422085814668964837567369532075590201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796046215422085814668964837567369532075590200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F02LogPositive.lo = N3.frac (3294865130635) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082F02LogPositive.hi = N3.frac (1647432565319) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082F02LogValue.lo = N3.frac (3294865130635) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082F02LogValue.hi = N3.frac (1647432565319) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3294865130635 : Int) * 1099511627776 = (3294865130635 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082F02LogPositive.lo = q11EdgeS004G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1647432565319 : Int) * 549755813888 = (1647432565319 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082F02LogPositive.hi = q11EdgeS004G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082F02AtanMagnitude : Rat := ((27600777618148082616149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082F02AtanReduced : Rat := ((5851776678550000000000 : Rat) / 27600777618148082616149)
def q11EdgeS004G030082F02AtanRatio : Rat := ((-246686523761651918597 : Rat) / 6838522773596607674388)
def q11EdgeS004G030082F02AtanDown : Rat := ((-19831381007 : Rat) / 549755813888)
def q11EdgeS004G030082F02AtanUp : Rat := ((-39662762013 : Rat) / 1099511627776)
def q11EdgeS004G030082F02AtanIndex : Nat := 1
theorem q11EdgeS004G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082F02AtanArgument = q11EdgeS004G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082F02AtanArgument = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (27600777618148082616149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27600777618148082616149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082F02AtanMagnitude = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27600777618148082616149 : Int) * 5851776678550000000000 = (27600777618148082616149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082F02AtanArgument = q11EdgeS004G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082F02AtanMagnitude = q11EdgeS004G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G030082F02AtanMagnitude = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (27600777618148082616149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21749000939598082616148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (27600777618148082616149 : Int) = (5851776678550000000000 : Int) * 1 * (27600777618148082616149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082F02AtanMagnitude) = N3.frac (5851776678550000000000) (27600777618148082616149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082F02AtanReduced = N3.frac (5851776678550000000000) (27600777618148082616149) := rfl
  have hInt14 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 27600777618148082616149 = (5851776678550000000000 : Int) * 27600777618148082616149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082F02AtanMagnitude) = q11EdgeS004G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082F02AtanIndex_exact : atIdx q11EdgeS004G030082F02AtanReduced = q11EdgeS004G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G030082F02AtanReduced = N3.frac (5851776678550000000000) (27600777618148082616149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27600777618148082616149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27600777618148082616148 rfl
  have hInt12 : (1 : Int) * 27600777618148082616149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19213435810251917383851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27600777618148082616149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27600777618148082616148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5851776678550000000000 : Int) * 8 < (3 : Int) * 27600777618148082616149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35988119426044247848446 rfl
  have hBridge25 : q11EdgeS004G030082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G030082F02AtanIndex]
theorem q11EdgeS004G030082F02AtanRatio_exact : (q11EdgeS004G030082F02AtanReduced - (q11EdgeS004G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082F02AtanReduced * ((q11EdgeS004G030082F02AtanIndex : Rat) / 4)) = q11EdgeS004G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G030082F02AtanReduced = N3.frac (5851776678550000000000) (27600777618148082616149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G030082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G030082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110403110472592330464596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (1 : Int) * 27600777618148082616149) * (110403110472592330464596 : Int) = (-4193670903948082616149 : Int) * 27600777618148082616149 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082F02AtanReduced - ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4193670903948082616149) (110403110472592330464596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (27600777618148082616149 : Int) = (1462944169637500000000 : Int) * 27600777618148082616149 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082F02AtanReduced * ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1462944169637500000000) (27600777618148082616149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27600777618148082616149 + (1462944169637500000000 : Int) * 1) * (27600777618148082616149 : Int) = (29063721787785582616149 : Int) * 1 * 27600777618148082616149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082F02AtanReduced * ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29063721787785582616149) (27600777618148082616149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (110403110472592330464596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27600777618148082616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6838522773596607674388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29063721787785582616149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4193670903948082616149 : Int) * 27600777618148082616149 * (6838522773596607674388 : Int) = (-246686523761651918597 : Int) * 110403110472592330464596 * (29063721787785582616149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F02AtanReduced - ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F02AtanReduced * ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-246686523761651918597) (6838522773596607674388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082F02AtanRatio = N3.frac (-246686523761651918597) (6838522773596607674388) := rfl
  have hInt35 : (6838522773596607674388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6838522773596607674388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-246686523761651918597 : Int) * 6838522773596607674388 = (-246686523761651918597 : Int) * 6838522773596607674388 := rfl
  have hBridge38 : ((q11EdgeS004G030082F02AtanReduced - ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F02AtanReduced * ((q11EdgeS004G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082F02AtanDown_exact : rdn q11EdgeS004G030082F02AtanRatio = q11EdgeS004G030082F02AtanDown := by
  have hBridge1 : q11EdgeS004G030082F02AtanRatio = N3.frac (-246686523761651918597) (6838522773596607674388) := rfl
  have hInt2 : 0 < (6838522773596607674388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-39662762014 : Int) * 6838522773596607674388 ≤ (-246686523761651918597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4904649363676330947160 rfl
  have hInt4 : (-246686523761651918597 : Int) * 1099511627776 < ((-39662762014 : Int)+1) * 6838522773596607674388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933873409920276727227 rfl
  have hBridge5 : (rdn q11EdgeS004G030082F02AtanRatio) = N3.frac (-39662762014) 1099511627776 := root129_rdn_cert (-39662762014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-39662762014 : Int) * 549755813888 = (-19831381007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082F02AtanRatio) = q11EdgeS004G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082F02AtanUp_exact : rup q11EdgeS004G030082F02AtanRatio = q11EdgeS004G030082F02AtanUp := by
  have hBridge1 : q11EdgeS004G030082F02AtanRatio = N3.frac (-246686523761651918597) (6838522773596607674388) := rfl
  have hInt2 : 0 < (6838522773596607674388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-39662762013 : Int)-1) * 6838522773596607674388 < (-246686523761651918597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4904649363676330947159 rfl
  have hInt4 : (-246686523761651918597 : Int) * 1099511627776 ≤ (-39662762013 : Int) * 6838522773596607674388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1933873409920276727228 rfl
  have hBridge5 : (rup q11EdgeS004G030082F02AtanRatio) = N3.frac (-39662762013) 1099511627776 := root129_rup_cert (-39662762013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F02AtanUp = N3.frac (-39662762013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-39662762013 : Int) * 1099511627776 = (-39662762013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082F02AtanRatio) = q11EdgeS004G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082F02AtanH0 : Rat := ((8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G030082F02AtanH1 : Rat := ((9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G030082F02AtanH2 : Rat := ((19113876449012804154490548784065592891813647032699563787227934520090916837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G030082F02AtanH3 : Rat := ((9033898697687789992168757472355370410621572684415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G030082F02AtanH4 : Rat := ((3321006450886427027435543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F02AtanP1 : Rat := ((393283672644800334049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G030082F02AtanP2 : Rat := ((154672047168982470579002166645701988734401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G030082F02AtanP3 : Rat := ((60829990766107218215544519975143512645411266166517399537919649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G030082F02AtanP4 : Rat := ((23923442175443938291698156028035033544569666838613766453322613680692515917720828801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G030082F02AtanP5 : Rat := ((9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G030082F02AtanP6 : Rat := ((3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G030082F02AtanH6_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 6 0 = q11EdgeS004G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082F02AtanH5_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 5 1 = q11EdgeS004G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-393283672644800334049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH6)) = q11EdgeS004G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 5 0 q11EdgeS004G030082F02AtanH6 q11EdgeS004G030082F02AtanH5 q11EdgeS004G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_299a6eb0cd0209ec : q11EdgeS004G030082F02AtanH4 = N3.frac (3321006450886427027435543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanH4_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 4 2 = q11EdgeS004G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH4 = N3.frac (3321006450886427027435543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_299a6eb0cd0209ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-393283672644800334049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-393283672644800334049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH5) = N3.frac (-393283672644800334049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-393283672644800334049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321006450886427027435543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH5)) = N3.frac (3321006450886427027435543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321006450886427027435543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321006450886427027435543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH5)) = q11EdgeS004G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 4 1 q11EdgeS004G030082F02AtanH5 q11EdgeS004G030082F02AtanH4 q11EdgeS004G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dcaaedb66fb6fecf : q11EdgeS004G030082F02AtanH3 = N3.frac (9033898697687789992168757472355370410621572684415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanH3_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 3 3 = q11EdgeS004G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH3 = N3.frac (9033898697687789992168757472355370410621572684415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcaaedb66fb6fecf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH4 = N3.frac (3321006450886427027435543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_299a6eb0cd0209ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-393283672644800334049 : Int) * (3321006450886427027435543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1306097613881687745220347153804396214215703607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH4) = N3.frac (-1306097613881687745220347153804396214215703607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1306097613881687745220347153804396214215703607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033898697687789992168757472355370410621572684415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH4)) = N3.frac (9033898697687789992168757472355370410621572684415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033898697687789992168757472355370410621572684415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033898697687789992168757472355370410621572684415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH4)) = q11EdgeS004G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 3 2 q11EdgeS004G030082F02AtanH4 q11EdgeS004G030082F02AtanH3 q11EdgeS004G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d24dc2c61d1a0ec : q11EdgeS004G030082F02AtanH2 = N3.frac (19113876449012804154490548784065592891813647032699563787227934520090916837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanH2_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 2 4 = q11EdgeS004G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH2 = N3.frac (19113876449012804154490548784065592891813647032699563787227934520090916837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d24dc2c61d1a0ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH3 = N3.frac (9033898697687789992168757472355370410621572684415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcaaedb66fb6fecf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-393283672644800334049 : Int) * (9033898697687789992168757472355370410621572684415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3552884858127732855718893233264332476165407631349548736516525656146335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH3) = N3.frac (-3552884858127732855718893233264332476165407631349548736516525656146335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3552884858127732855718893233264332476165407631349548736516525656146335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19113876449012804154490548784065592891813647032699563787227934520090916837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH3)) = N3.frac (19113876449012804154490548784065592891813647032699563787227934520090916837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19113876449012804154490548784065592891813647032699563787227934520090916837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19113876449012804154490548784065592891813647032699563787227934520090916837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH3)) = q11EdgeS004G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 2 3 q11EdgeS004G030082F02AtanH3 q11EdgeS004G030082F02AtanH2 q11EdgeS004G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d0f8d6b149fbef5 : q11EdgeS004G030082F02AtanH1 = N3.frac (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanH1_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 1 5 = q11EdgeS004G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH1 = N3.frac (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d0f8d6b149fbef5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH2 = N3.frac (19113876449012804154490548784065592891813647032699563787227934520090916837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d24dc2c61d1a0ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-393283672644800334049 : Int) * (19113876449012804154490548784065592891813647032699563787227934520090916837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7517175528346710312189668350186172320728394909700668043180885145298069285760907142348278483013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH2) = N3.frac (-7517175528346710312189668350186172320728394909700668043180885145298069285760907142348278483013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7517175528346710312189668350186172320728394909700668043180885145298069285760907142348278483013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH2)) = N3.frac (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH2)) = q11EdgeS004G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 1 4 q11EdgeS004G030082F02AtanH2 q11EdgeS004G030082F02AtanH1 q11EdgeS004G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5678b4b9932c7c32 : q11EdgeS004G030082F02AtanH0 = N3.frac (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanH0_exact : hsum (-q11EdgeS004G030082F02AtanDown ^ 2) 0 6 = q11EdgeS004G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge8 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (-393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F02AtanH0 = N3.frac (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5678b4b9932c7c32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F02AtanH1 = N3.frac (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d0f8d6b149fbef5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-393283672644800334049 : Int) * (9629455584192946825493474670031972782234442399316603821366323243896357334138613449406562699687867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3787107657721383461428437487417049189707553971170968633148774855827706151057449363758048263278513377179223909632283483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH1) = N3.frac (-3787107657721383461428437487417049189707553971170968633148774855827706151057449363758048263278513377179223909632283483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3787107657721383461428437487417049189707553971170968633148774855827706151057449363758048263278513377179223909632283483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH1)) = N3.frac (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F02AtanDown ^ 2)) * q11EdgeS004G030082F02AtanH1)) = q11EdgeS004G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F02AtanDown ^ 2) 0 5 q11EdgeS004G030082F02AtanH1 q11EdgeS004G030082F02AtanH0 q11EdgeS004G030082F02AtanH1_exact hBridge33
theorem q11EdgeS004G030082F02AtanP0_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_458f7709b591dab4 : q11EdgeS004G030082F02AtanP1 = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP1_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP1 = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_458f7709b591dab4
  have hBridge2 : q11EdgeS004G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP0 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393283672644800334049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (393283672644800334049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP0 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 0 q11EdgeS004G030082F02AtanP0 q11EdgeS004G030082F02AtanP1 q11EdgeS004G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_531adbf86b78ac84 : q11EdgeS004G030082F02AtanP2 = N3.frac (154672047168982470579002166645701988734401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP2_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP2 = N3.frac (154672047168982470579002166645701988734401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_531adbf86b78ac84
  have hBridge2 : q11EdgeS004G030082F02AtanP1 = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_458f7709b591dab4
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393283672644800334049 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (154672047168982470579002166645701988734401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP1 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (154672047168982470579002166645701988734401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154672047168982470579002166645701988734401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (154672047168982470579002166645701988734401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP1 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 1 q11EdgeS004G030082F02AtanP1 q11EdgeS004G030082F02AtanP2 q11EdgeS004G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a992dfb627c3fea0 : q11EdgeS004G030082F02AtanP3 = N3.frac (60829990766107218215544519975143512645411266166517399537919649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP3_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP3 = N3.frac (60829990766107218215544519975143512645411266166517399537919649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a992dfb627c3fea0
  have hBridge2 : q11EdgeS004G030082F02AtanP2 = N3.frac (154672047168982470579002166645701988734401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_531adbf86b78ac84
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154672047168982470579002166645701988734401 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (60829990766107218215544519975143512645411266166517399537919649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP2 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (60829990766107218215544519975143512645411266166517399537919649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60829990766107218215544519975143512645411266166517399537919649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (60829990766107218215544519975143512645411266166517399537919649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP2 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 2 q11EdgeS004G030082F02AtanP2 q11EdgeS004G030082F02AtanP3 q11EdgeS004G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70e82dd1dffa7c4f : q11EdgeS004G030082F02AtanP4 = N3.frac (23923442175443938291698156028035033544569666838613766453322613680692515917720828801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP4_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP4 = N3.frac (23923442175443938291698156028035033544569666838613766453322613680692515917720828801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70e82dd1dffa7c4f
  have hBridge2 : q11EdgeS004G030082F02AtanP3 = N3.frac (60829990766107218215544519975143512645411266166517399537919649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a992dfb627c3fea0
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60829990766107218215544519975143512645411266166517399537919649 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23923442175443938291698156028035033544569666838613766453322613680692515917720828801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP3 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (23923442175443938291698156028035033544569666838613766453322613680692515917720828801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23923442175443938291698156028035033544569666838613766453322613680692515917720828801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23923442175443938291698156028035033544569666838613766453322613680692515917720828801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP3 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 3 q11EdgeS004G030082F02AtanP3 q11EdgeS004G030082F02AtanP4 q11EdgeS004G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8358d86e1b8f3365 : q11EdgeS004G030082F02AtanP5 = N3.frac (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP5_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP5 = N3.frac (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8358d86e1b8f3365
  have hBridge2 : q11EdgeS004G030082F02AtanP4 = N3.frac (23923442175443938291698156028035033544569666838613766453322613680692515917720828801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70e82dd1dffa7c4f
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23923442175443938291698156028035033544569666838613766453322613680692515917720828801 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP4 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP4 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 4 q11EdgeS004G030082F02AtanP4 q11EdgeS004G030082F02AtanP5 q11EdgeS004G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea5f187f7d707969 : q11EdgeS004G030082F02AtanP6 = N3.frac (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanP6_exact : (q11EdgeS004G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G030082F02AtanP6 = N3.frac (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea5f187f7d707969
  have hBridge2 : q11EdgeS004G030082F02AtanP5 = N3.frac (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8358d86e1b8f3365
  have hBridge3 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19831381007 : Int) * (-19831381007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (393283672644800334049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F02AtanDown ^ 2) = (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanDown) := pow_two q11EdgeS004G030082F02AtanDown
  have hBridge10 : (q11EdgeS004G030082F02AtanDown ^ 2) = N3.frac (393283672644800334049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9408699201064103787828644593693666347405846872720095168003928490172679430316009107141277481609940145249 : Int) * (393283672644800334049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F02AtanP5 * (q11EdgeS004G030082F02AtanDown ^ 2)) = N3.frac (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F02AtanP5 * (q11EdgeS004G030082F02AtanDown ^ 2)) = q11EdgeS004G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F02AtanDown ^ 2) 5 q11EdgeS004G030082F02AtanP5 q11EdgeS004G030082F02AtanP6 q11EdgeS004G030082F02AtanP5_exact hBridge19
def q11EdgeS004G030082F02AtanSeries : QI := ⟨((-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463 : Rat) / (45045 * 2 ^ 507)), ((-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G030082F02AtanShifted : QI := ⟨((376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082F02AtanPositive : QI := ⟨((2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082F02AtanValue : QI := ⟨((1497397509005 : Rat) / 1099511627776), ((1497397509007 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bda02bdda35d9c98 : q11EdgeS004G030082F02AtanSeries.lo = N3.frac (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58289c98ef7c62ce : q11EdgeS004G030082F02AtanSeries.hi = N3.frac (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanSeries_exact : atser q11EdgeS004G030082F02AtanRatio = q11EdgeS004G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082F02AtanRatio q11EdgeS004G030082F02AtanDown q11EdgeS004G030082F02AtanUp q11EdgeS004G030082F02AtanH0 q11EdgeS004G030082F02AtanP6 q11EdgeS004G030082F02AtanSeries
    q11EdgeS004G030082F02AtanDown_exact q11EdgeS004G030082F02AtanUp_exact q11EdgeS004G030082F02AtanH0_exact q11EdgeS004G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02AtanDown = N3.frac (-19831381007) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082F02AtanUp = N3.frac (-39662762013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F02AtanH0 = N3.frac (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5678b4b9932c7c32
  have hBridge7 : q11EdgeS004G030082F02AtanP6 = N3.frac (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea5f187f7d707969
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19831381007 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19831381006 rfl
  have hBridge11 : q11EdgeS004G030082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-19831381007 : Int) * (8734001786454718326653571495120430748224775426647246484451064770469703553896163975823469636420000379128098599220807232677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-173207317143002170888732459617047903518003610362852525620590366710019693527656787120303162932540790993573773780610821553318887565739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) = N3.frac (-173207317143002170888732459617047903518003610362852525620590366710019693527656787120303162932540790993573773780610821553318887565739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082F02AtanDown) = N3.frac (19831381007) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19831381007) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19831381007 : Int) * (3700287776604689432879051791245509398635173071955915403967701256644531147441200092403116720655691683602430934303450780283201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) = N3.frac (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat)) = N3.frac (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-173207317143002170888732459617047903518003610362852525620590366710019693527656787120303162932540790993573773780610821553318887565739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) - (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat))) = N3.frac (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-173207317143002170888732459617047903518003610362852525620590366710019693527656787120303162932540790993573773780610821553318887565739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (73381816733392496966331229021075523962133562981344385083543803142470387547785332161769813921615408640641102169574718578667602392563407 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-680533092981153457080349778849730033581094791772045222598971672756693488325631238617351892710043931577530142976095660201089797173050235218638048509198032953 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) + (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat))) = N3.frac (-680533092981153457080349778849730033581094791772045222598971672756693488325631238617351892710043931577530142976095660201089797173050235218638048509198032953) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-39662762013 : Int) * 549755813888 - (-19831381007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G030082F02AtanUp - q11EdgeS004G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-680533092981153457080349778849730033581094791772045222598971672756693488325631238617351892710043931577530142976095660201089797173050235218638048509198032953 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) + (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F02AtanUp - q11EdgeS004G030082F02AtanDown)) = N3.frac (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082F02AtanSeries.lo = N3.frac (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bda02bdda35d9c98
  have hBridge53 : q11EdgeS004G030082F02AtanSeries.hi = N3.frac (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58289c98ef7c62ce
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) - (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat))) = q11EdgeS004G030082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082F02AtanDown * q11EdgeS004G030082F02AtanH0) + (((-q11EdgeS004G030082F02AtanDown) * q11EdgeS004G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F02AtanUp - q11EdgeS004G030082F02AtanDown)) = q11EdgeS004G030082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1cb6f0ce14d93b29 : q11EdgeS004G030082F02AtanShifted.lo = N3.frac (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a588d34dcece7b03 : q11EdgeS004G030082F02AtanShifted.hi = N3.frac (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanShifted_exact : atanS q11EdgeS004G030082F02AtanReduced = q11EdgeS004G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082F02AtanReduced q11EdgeS004G030082F02AtanRatio q11EdgeS004G030082F02AtanIndex q11EdgeS004G030082F02AtanSeries q11EdgeS004G030082F02AtanShifted
    q11EdgeS004G030082F02AtanIndex_exact q11EdgeS004G030082F02AtanRatio_exact q11EdgeS004G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082F02AtanSeries.lo = N3.frac (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bda02bdda35d9c98
  have hBridge9 : q11EdgeS004G030082F02AtanSeries.hi = N3.frac (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58289c98ef7c62ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-680533092981153457588885768812140037557770208888098603656557264217410076954589794394671678416196283458594953452890442080732635208203034968804533089662443463 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G030082F02AtanSeries.lo) = N3.frac (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-680533092963988031854643740023731004379918866937762312035453163785691202528960722262965132168256921273270499929111480011592267714026131939283368234341851193 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G030082F02AtanSeries.hi) = N3.frac (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082F02AtanShifted.lo = N3.frac (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cb6f0ce14d93b29
  have hBridge21 : q11EdgeS004G030082F02AtanShifted.hi = N3.frac (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a588d34dcece7b03
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G030082F02AtanSeries.lo) = q11EdgeS004G030082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G030082F02AtanSeries.hi) = q11EdgeS004G030082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fcebff62fc0a2b88 : q11EdgeS004G030082F02AtanPositive.lo = N3.frac (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9fd0af3266eb8ef : q11EdgeS004G030082F02AtanPositive.hi = N3.frac (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F02AtanPositive_exact : atanP q11EdgeS004G030082F02AtanMagnitude = q11EdgeS004G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082F02AtanMagnitude q11EdgeS004G030082F02AtanReduced q11EdgeS004G030082F02AtanShifted q11EdgeS004G030082F02AtanPositive
    q11EdgeS004G030082F02AtanReduced_exact q11EdgeS004G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02AtanMagnitude = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (27600777618148082616149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21749000939598082616148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082F02AtanShifted.lo = N3.frac (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cb6f0ce14d93b29
  have hBridge24 : q11EdgeS004G030082F02AtanShifted.hi = N3.frac (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a588d34dcece7b03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (376042598575974649087008655225179272636412041212734318713433630275786381782041381558625074211201761098054201954074585730131388235789038412550046346956128006651545162411799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F02AtanShifted.hi) = N3.frac (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (376042598574337626518116252762107873798869904142736751746721312568867150662232093895285986243915098528202137796699538773553232688653919495126285567239197560245913240408297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F02AtanShifted.lo) = N3.frac (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082F02AtanPositive.lo = N3.frac (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcebff62fc0a2b88
  have hBridge46 : q11EdgeS004G030082F02AtanPositive.hi = N3.frac (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9fd0af3266eb8ef
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F02AtanShifted.hi) = q11EdgeS004G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F02AtanShifted.lo) = q11EdgeS004G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082F02AtanValue_exact : atanI q11EdgeS004G030082F02AtanArgument = q11EdgeS004G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082F02AtanArgument q11EdgeS004G030082F02AtanMagnitude q11EdgeS004G030082F02AtanPositive q11EdgeS004G030082F02AtanValue
    q11EdgeS004G030082F02AtanMagnitude_exact q11EdgeS004G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02AtanArgument = N3.frac (27600777618148082616149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (27600777618148082616149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27600777618148082616149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F02AtanPositive.lo = N3.frac (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcebff62fc0a2b88
  have hBridge10 : q11EdgeS004G030082F02AtanPositive.hi = N3.frac (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9fd0af3266eb8ef
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1497397509005 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168999362813966225469535829081967643822267869505155240537309570474792832053145924308638592855851946436235963684714868543316530399202729006380183362909351962030907857043456 rfl
  have hInt13 : (2451273438833753980060082241731046124937981612831690309934977298273117079422145831894573894013882144112721777781991465833617295292010289640074925818402141542113703828328681 : Int) * 1099511627776 < ((1497397509005 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1630925929333027311331539975283257012081035853200043165740459712678165503628599257877847018824084000327212408953541276459249281626058593382379381154466648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G030082F02AtanPositive.lo) = N3.frac (1497397509005) 1099511627776 := root129_rdn_cert (1497397509005 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1497397509007 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168999429991101161458071556655523384569583693830238902342537943339255062380806198757483721139952733296858359324615315227145380694900668286121337536360742237953751030693887 rfl
  have hInt17 : (2451273438835391002637974270654852491459529128923514000181206134593562302573343965973677773659577532593506269997766192524012692702336689282511515658245378600463133572919063 : Int) * 1099511627776 ≤ (1497397509007 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1630925862155892375343004247709701271333720028874959503935231339813703273300938983429001890539983213466590013313640829775420431330360654102638226981015257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G030082F02AtanPositive.hi) = N3.frac (1497397509007) 1099511627776 := root129_rup_cert (1497397509007 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082F02AtanValue.lo = N3.frac (1497397509005) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082F02AtanValue.hi = N3.frac (1497397509007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1497397509005 : Int) * 1099511627776 = (1497397509005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082F02AtanPositive.lo) = q11EdgeS004G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1497397509007 : Int) * 1099511627776 = (1497397509007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082F02AtanPositive.hi) = q11EdgeS004G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082F02 : EV := ⟨⟨((3787754264677 : Rat) / 1099511627776), ((3787754264687 : Rat) / 1099511627776)⟩, ⟨((3294865130635 : Rat) / 2199023255552), ((1647432565319 : Rat) / 1099511627776)⟩, ⟨((1497397509005 : Rat) / 1099511627776), ((1497397509007 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082F02AtU_exact : edge q11EdgeS004G030082F02U q11EdgeS004G030082Y = q11EdgeS004G030082F02 := by
  refine q11Edge082_exact q11EdgeS004G030082F02U q11EdgeS004G030082Y q11EdgeS004G030082F02LogArgument q11EdgeS004G030082F02AtanArgument q11EdgeS004G030082F02LogValue q11EdgeS004G030082F02AtanValue q11EdgeS004G030082F02
    q11EdgeS004G030082F02LogArgument_exact q11EdgeS004G030082F02AtanArgument_exact q11EdgeS004G030082F02LogValue_exact q11EdgeS004G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F02U = N3.frac (27600777618148082616149) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (27600777618148082616149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27600777618148082616149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082F02LogValue.lo = N3.frac (3294865130635) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082F02LogValue.hi = N3.frac (1647432565319) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3294865130635 : Int) * (2199023255552 : Int) = (3294865130635 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) = N3.frac (3294865130635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1647432565319 : Int) * (1099511627776 : Int) = (1647432565319 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) = N3.frac (1647432565319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082F02AtanValue.lo = N3.frac (1497397509005) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082F02AtanValue.hi = N3.frac (1497397509007) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3294865130635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1095841875083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (1095841875083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27600777618148082616149 : Int) * (1095841875083 : Int) * (13866983393440104243676326133760000 : Int) = (30246087898820293424041916296515367 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (30246087898820293424041916296515367) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (1497397509005 : Int) * (10833580776125081440372129792 : Int) = (13691305971428629086473046875 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.lo) = N3.frac (13691305971428629086473046875) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30246087898820293424041916296515367 : Int) * 10833580776125081440372129792 + (13691305971428629086473046875 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (47770959542248938654727416296515367 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.lo)) = N3.frac (47770959542248938654727416296515367) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1647432565319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (547920937543 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (547920937543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27600777618148082616149 : Int) * (547920937543 : Int) * (6933491696720052121838163066880000 : Int) = (15123043949451547878448180272181907 : Int) * 6305973962953478005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (15123043949451547878448180272181907) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (1497397509007 : Int) * (10833580776125081440372129792 : Int) = (13691305971446915888593515625 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.hi) = N3.frac (13691305971446915888593515625) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15123043949451547878448180272181907 : Int) * 10833580776125081440372129792 + (13691305971446915888593515625 : Int) * 6933491696720052121838163066880000) * (6933491696720052121838163066880000 : Int) = (23885479771177574047148030272181907 : Int) * 6933491696720052121838163066880000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.hi)) = N3.frac (23885479771177574047148030272181907) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3787754264677 : Int) * 13866983393440104243676326133760000 ≤ (47770959542248938654727416296515367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11678149119259207783453501572513792 rfl
  have hInt80 : (47770959542248938654727416296515367 : Int) * 1099511627776 < ((3787754264677 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2188834274180896460222824561246207 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.lo))) = N3.frac (3787754264677) 1099511627776 := root129_rdn_cert (3787754264677 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6933491696720052121838163066880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3787754264687 : Int)-1) * 6933491696720052121838163066880000 < (23885479771177574047148030272181907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1826906181797504915835856546168831 rfl
  have hInt84 : (23885479771177574047148030272181907 : Int) * 1099511627776 ≤ (3787754264687 : Int) * 6933491696720052121838163066880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5106585514922547206002306520711168 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.hi))) = N3.frac (3787754264687) 1099511627776 := root129_rup_cert (3787754264687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082F02.g.lo = N3.frac (3787754264677) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3787754264677 : Int) * 1099511627776 = (3787754264677 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.lo))) = q11EdgeS004G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082F02.g.hi = N3.frac (3787754264687) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3787754264687 : Int) * 1099511627776 = (3787754264687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F02AtanValue.hi))) = q11EdgeS004G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082F02.l.lo = N3.frac (3294865130635) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3294865130635 : Int) * 2199023255552 = (3294865130635 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.lo) = q11EdgeS004G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082F02.l.hi = N3.frac (1647432565319) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1647432565319 : Int) * 1099511627776 = (1647432565319 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F02LogValue.hi) = q11EdgeS004G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082F02.a.lo = N3.frac (1497397509005) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1497397509005 : Int) * 1099511627776 = (1497397509005 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082F02AtanValue.lo = q11EdgeS004G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082F02.a.hi = N3.frac (1497397509007) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1497397509007 : Int) * 1099511627776 = (1497397509007 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082F02AtanValue.hi = q11EdgeS004G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082F02_exact : edge (q11EdgeS004G030082X + frequencyEdge 2) q11EdgeS004G030082Y = q11EdgeS004G030082F02 := by
  rw [q11EdgeS004G030082F02U_exact]
  exact q11EdgeS004G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
