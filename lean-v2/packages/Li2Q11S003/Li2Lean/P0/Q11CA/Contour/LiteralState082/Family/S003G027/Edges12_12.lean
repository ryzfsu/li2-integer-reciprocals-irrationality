/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G027.Coordinates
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
def q11EdgeS003G027082F03U : Rat := ((750452144839226229 : Rat) / 128627722502605000)
def q11EdgeS003G027082F03LogArgument : Rat := ((565556439140783842474970615441560441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082F03AtanArgument : Rat := ((750452144839226229 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082F03U_exact : q11EdgeS003G027082X + frequencyEdge 3 = q11EdgeS003G027082F03U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 2 + (7 : Int) * 128627722502605000) * (128627722502605000 : Int) = (750452144839226229 : Int) * 128627722502605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G027082X + frequencyEdge 3) = N3.frac (750452144839226229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082F03U = N3.frac (750452144839226229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (750452144839226229 : Int) * 128627722502605000 = (750452144839226229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X + frequencyEdge 3) = q11EdgeS003G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082F03LogArgument_exact : q11EdgeS003G027082F03U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082F03LogArgument := by
  have hBridge1 : q11EdgeS003G027082F03U = N3.frac (750452144839226229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (750452144839226229 : Int) * (750452144839226229 : Int) * (16545090996207156684231786025000000 : Int) = (563178421693794982412470615441560441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082F03U * q11EdgeS003G027082F03U) = N3.frac (563178421693794982412470615441560441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03U ^ 2) = (q11EdgeS003G027082F03U * q11EdgeS003G027082F03U) := pow_two q11EdgeS003G027082F03U
  have hBridge8 : (q11EdgeS003G027082F03U ^ 2) = N3.frac (563178421693794982412470615441560441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((563178421693794982412470615441560441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082F03U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082F03LogArgument = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 = (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082F03U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082F03AtanArgument_exact : q11EdgeS003G027082F03U / q11EdgeS003G027082Y = q11EdgeS003G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G027082F03U = N3.frac (750452144839226229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (750452144839226229 : Int) * 25725544500521 * (48764920250000000 : Int) = (750452144839226229 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082F03U / q11EdgeS003G027082Y) = N3.frac (750452144839226229) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082F03AtanArgument = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (750452144839226229 : Int) * 48764920250000000 = (750452144839226229 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082F03U / q11EdgeS003G027082Y) = q11EdgeS003G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082F03LogK : Int := 5
def q11EdgeS003G027082F03LogDown : Rat := ((146813723219 : Rat) / 137438953472)
def q11EdgeS003G027082F03LogUp : Rat := ((1174509785753 : Rat) / 1099511627776)
def q11EdgeS003G027082F03LogY : Rat := ((9374769747 : Rat) / 284252676691)
theorem q11EdgeS003G027082F03LogK_exact : logRed q11EdgeS003G027082F03LogArgument = q11EdgeS003G027082F03LogK := by
  have hBridge1 : q11EdgeS003G027082F03LogArgument = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7260823395613878245411030232809161 : Int) * 565556439140783842474970615441560441 + (-248194792388560677964258268053587552 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082F03LogArgument.num = (565556439140783842474970615441560441 : Int) ∧ q11EdgeS003G027082F03LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (7260823395613878245411030232809161) (-248194792388560677964258268053587552) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 565556439140783842474970615441560441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (565556439140783842474970615441560441 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 565556439140783842474970615441560441 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565556439140783842474970615441560441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082F03LogArgument / pow2z (5 : Int)) = N3.frac (565556439140783842474970615441560441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (529442911878629013895417152800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529442911878629013895417152799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (565556439140783842474970615441560441 : Int) * 3 ≤ (4 : Int) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421102330092164528156756764875318677 rfl
  have hBridge42 : (q11EdgeS003G027082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (529442911878629013895417152800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529442911878629013895417152799999999 rfl
  have hInt45 : (2 : Int) * 529442911878629013895417152800000000 ≤ (565556439140783842474970615441560441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637783493665093499634077540724681323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 113 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 565556439140783842474970615441560441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G027082F03LogDown_exact : rdn (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK) = q11EdgeS003G027082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogArgument = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565556439140783842474970615441560441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK) = N3.frac (565556439140783842474970615441560441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529442911878629013895417152800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1174509785752 : Int) * 529442911878629013895417152800000000 ≤ (565556439140783842474970615441560441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397942530417478852124794579798409216 rfl
  have hInt18 : (565556439140783842474970615441560441 : Int) * 1099511627776 < ((1174509785752 : Int)+1) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131500381461150161770622573001590783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK)) = N3.frac (1174509785752) 1099511627776 := root129_rdn_cert (1174509785752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F03LogDown = N3.frac (146813723219) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1174509785752 : Int) * 137438953472 = (146813723219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK)) = q11EdgeS003G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F03LogUp_exact : rup (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK) = q11EdgeS003G027082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogArgument = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565556439140783842474970615441560441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (565556439140783842474970615441560441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK) = N3.frac (565556439140783842474970615441560441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529442911878629013895417152800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1174509785753 : Int)-1) * 529442911878629013895417152800000000 < (565556439140783842474970615441560441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397942530417478852124794579798409215 rfl
  have hInt18 : (565556439140783842474970615441560441 : Int) * 1099511627776 ≤ (1174509785753 : Int) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131500381461150161770622573001590784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK)) = N3.frac (1174509785753) 1099511627776 := root129_rup_cert (1174509785753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F03LogUp = N3.frac (1174509785753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1174509785753 : Int) * 1099511627776 = (1174509785753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082F03LogArgument / pow2z q11EdgeS003G027082F03LogK)) = q11EdgeS003G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F03LogY_exact : logCoordinate q11EdgeS003G027082F03LogDown = q11EdgeS003G027082F03LogY := by
  have hBridge1 : q11EdgeS003G027082F03LogDown = N3.frac (146813723219) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((146813723219 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9374769747 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082F03LogDown - (1 : Rat)) = N3.frac (9374769747) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((146813723219 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (284252676691 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082F03LogDown + (1 : Rat)) = N3.frac (284252676691) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9374769747 : Int) * 137438953472 * (284252676691 : Int) = (9374769747 : Int) * 137438953472 * (284252676691 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082F03LogDown - (1 : Rat)) / (q11EdgeS003G027082F03LogDown + (1 : Rat))) = N3.frac (9374769747) (284252676691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082F03LogDown = ((q11EdgeS003G027082F03LogDown - (1 : Rat)) / (q11EdgeS003G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082F03LogDown = N3.frac (9374769747) (284252676691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt23 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9374769747 : Int) * 284252676691 = (9374769747 : Int) * 284252676691 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082F03LogDown = q11EdgeS003G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082F03LogH0 : Rat := ((189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276 : Rat) / 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055)
def q11EdgeS003G027082F03LogH1 : Rat := ((2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407 : Rat) / 7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965)
def q11EdgeS003G027082F03LogH2 : Rat := ((5807077678811431496827490530356599044448746150271776948310355542838176 : Rat) / 29012828258361801576532682378866125292161896363941170331646368762240255)
def q11EdgeS003G027082F03LogH3 : Rat := ((71875109469937562353617890026412441761527249575 : Rat) / 502700106205388605745463485749331025863849280797)
def q11EdgeS003G027082F03LogH4 : Rat := ((889586403036263319800372 : Rat) / 7999158836393819296238619)
def q11EdgeS003G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F03LogP1 : Rat := ((87886307809266444009 : Rat) / 80799584205998174709481)
def q11EdgeS003G027082F03LogP2 : Rat := ((7724003100345127940858746924971931992081 : Rat) / 6528572807862189685006019295445857478751289361)
def q11EdgeS003G027082F03LogP3 : Rat := ((678834113996660242695382565210295763174851260232974417892729 : Rat) / 527505968333850937755139679615747732584761752071657642393570341131641)
def q11EdgeS003G027082F03LogP4 : Rat := ((59660223894141148570298269116758738954776880075842772680298154014918541046710561 : Rat) / 42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321)
def q11EdgeS003G027082F03LogP5 : Rat := ((5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049 : Rat) / 3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401)
def q11EdgeS003G027082F03LogP6 : Rat := ((460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441 : Rat) / 278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881)
theorem q11EdgeS003G027082F03LogH6_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 6 0 = q11EdgeS003G027082F03LogH6 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082F03LogH5_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 5 1 = q11EdgeS003G027082F03LogH5 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 80799584205998174709481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH6)) = q11EdgeS003G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 5 0 q11EdgeS003G027082F03LogH6 q11EdgeS003G027082F03LogH5 q11EdgeS003G027082F03LogH6_exact hBridge32
theorem q11EdgeS003G027082F03LogH4_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 4 2 = q11EdgeS003G027082F03LogH4 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH4 = N3.frac (889586403036263319800372) (7999158836393819296238619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (888795426265979921804291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (1 : Int) * (888795426265979921804291 : Int) = (87886307809266444009 : Int) * 80799584205998174709481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH5) = N3.frac (87886307809266444009) (888795426265979921804291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (888795426265979921804291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7999158836393819296238619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 888795426265979921804291 + (87886307809266444009 : Int) * 9) * (7999158836393819296238619 : Int) = (889586403036263319800372 : Int) * 9 * 888795426265979921804291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH5)) = N3.frac (889586403036263319800372) (7999158836393819296238619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7999158836393819296238619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7999158836393819296238619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (889586403036263319800372 : Int) * 7999158836393819296238619 = (889586403036263319800372 : Int) * 7999158836393819296238619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH5)) = q11EdgeS003G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 4 1 q11EdgeS003G027082F03LogH5 q11EdgeS003G027082F03LogH4 q11EdgeS003G027082F03LogH5_exact hBridge32
theorem q11EdgeS003G027082F03LogH3_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 3 3 = q11EdgeS003G027082F03LogH3 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH3 = N3.frac (71875109469937562353617890026412441761527249575) (502700106205388605745463485749331025863849280797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH4 = N3.frac (889586403036263319800372) (7999158836393819296238619) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7999158836393819296238619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71814300886484086535066212249904432266264182971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (889586403036263319800372 : Int) * (71814300886484086535066212249904432266264182971 : Int) = (8686940493353688364525396644001356466152372 : Int) * 80799584205998174709481 * 7999158836393819296238619 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH4) = N3.frac (8686940493353688364525396644001356466152372) (71814300886484086535066212249904432266264182971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71814300886484086535066212249904432266264182971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502700106205388605745463485749331025863849280797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71814300886484086535066212249904432266264182971 + (8686940493353688364525396644001356466152372 : Int) * 7) * (502700106205388605745463485749331025863849280797 : Int) = (71875109469937562353617890026412441761527249575 : Int) * 7 * 71814300886484086535066212249904432266264182971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH4)) = N3.frac (71875109469937562353617890026412441761527249575) (502700106205388605745463485749331025863849280797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502700106205388605745463485749331025863849280797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502700106205388605745463485749331025863849280797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71875109469937562353617890026412441761527249575 : Int) * 502700106205388605745463485749331025863849280797 = (71875109469937562353617890026412441761527249575 : Int) * 502700106205388605745463485749331025863849280797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH4)) = q11EdgeS003G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 3 2 q11EdgeS003G027082F03LogH4 q11EdgeS003G027082F03LogH3 q11EdgeS003G027082F03LogH4_exact hBridge32
theorem q11EdgeS003G027082F03LogH2_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 2 4 = q11EdgeS003G027082F03LogH2 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH2 = N3.frac (5807077678811431496827490530356599044448746150271776948310355542838176) (29012828258361801576532682378866125292161896363941170331646368762240255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH3 = N3.frac (71875109469937562353617890026412441761527249575) (502700106205388605745463485749331025863849280797) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502700106205388605745463485749331025863849280797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5802565651672360315306536475773225058432379272788234066329273752448051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (71875109469937562353617890026412441761527249575 : Int) * (5802565651672360315306536475773225058432379272788234066329273752448051 : Int) = (902405427814236304190810916674797203273375496708576396216358078025 : Int) * 80799584205998174709481 * 502700106205388605745463485749331025863849280797 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH3) = N3.frac (902405427814236304190810916674797203273375496708576396216358078025) (5802565651672360315306536475773225058432379272788234066329273752448051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5802565651672360315306536475773225058432379272788234066329273752448051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29012828258361801576532682378866125292161896363941170331646368762240255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5802565651672360315306536475773225058432379272788234066329273752448051 + (902405427814236304190810916674797203273375496708576396216358078025 : Int) * 5) * (29012828258361801576532682378866125292161896363941170331646368762240255 : Int) = (5807077678811431496827490530356599044448746150271776948310355542838176 : Int) * 5 * 5802565651672360315306536475773225058432379272788234066329273752448051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH3)) = N3.frac (5807077678811431496827490530356599044448746150271776948310355542838176) (29012828258361801576532682378866125292161896363941170331646368762240255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29012828258361801576532682378866125292161896363941170331646368762240255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29012828258361801576532682378866125292161896363941170331646368762240255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5807077678811431496827490530356599044448746150271776948310355542838176 : Int) * 29012828258361801576532682378866125292161896363941170331646368762240255 = (5807077678811431496827490530356599044448746150271776948310355542838176 : Int) * 29012828258361801576532682378866125292161896363941170331646368762240255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH3)) = q11EdgeS003G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 2 3 q11EdgeS003G027082F03LogH3 q11EdgeS003G027082F03LogH2 q11EdgeS003G027082F03LogH3_exact hBridge32
theorem q11EdgeS003G027082F03LogH1_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 1 5 = q11EdgeS003G027082F03LogH1 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH1 = N3.frac (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407) (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH2 = N3.frac (5807077678811431496827490530356599044448746150271776948310355542838176) (29012828258361801576532682378866125292161896363941170331646368762240255) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29012828258361801576532682378866125292161896363941170331646368762240255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (5807077678811431496827490530356599044448746150271776948310355542838176 : Int) * (2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655 : Int) = (510362616352341966855415371886996309513135525335897651003896318389766818319165558851687584 : Int) * 80799584205998174709481 * 29012828258361801576532682378866125292161896363941170331646368762240255 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH2) = N3.frac (510362616352341966855415371886996309513135525335897651003896318389766818319165558851687584) (2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655 + (510362616352341966855415371886996309513135525335897651003896318389766818319165558851687584 : Int) * 3) * (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 : Int) = (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407 : Int) * 3 * 2344224459915667753256566660303356480986941714338443765027603557027079358872850035097348357655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH2)) = N3.frac (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407) (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407 : Int) * 7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 = (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407 : Int) * 7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH2)) = q11EdgeS003G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 1 4 q11EdgeS003G027082F03LogH2 q11EdgeS003G027082F03LogH1 q11EdgeS003G027082F03LogH2_exact hBridge32
theorem q11EdgeS003G027082F03LogH0_exact : hsum (q11EdgeS003G027082F03LogY ^ 2) 0 6 = q11EdgeS003G027082F03LogH0 := by
  have hBridge1 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt2 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge6 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge8 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F03LogH0 = N3.frac (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276) (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F03LogH1 = N3.frac (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407) (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965) := rfl
  have hInt19 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87886307809266444009 : Int) * (2345755547764724779157132906419017469915481120914451457980615245982248659327807531773903420407 : Int) * (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) = (68719931372048338788484584816801609141624158618513715357831147085364802131362434415405333361091255922391684497221 : Int) * 80799584205998174709481 * 7032673379747003259769699980910069442960825143015331295082810671081238076618550105292045072965 := rfl
  have hBridge23 : ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH1) = N3.frac (68719931372048338788484584816801609141624158618513715357831147085364802131362434415405333361091255922391684497221) (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 + (68719931372048338788484584816801609141624158618513715357831147085364802131362434415405333361091255922391684497221 : Int) * 1) * (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) = (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276 : Int) * 1 * 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH1)) = N3.frac (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276) (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276 : Int) * 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 = (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276 : Int) * 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F03LogY ^ 2) * q11EdgeS003G027082F03LogH1)) = q11EdgeS003G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 0 5 q11EdgeS003G027082F03LogH1 q11EdgeS003G027082F03LogH0 q11EdgeS003G027082F03LogH1_exact hBridge32
theorem q11EdgeS003G027082F03LogP0_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F03LogP0 := by
  have hBridge1 : q11EdgeS003G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F03LogP1_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F03LogP1 := by
  have hBridge1 : q11EdgeS003G027082F03LogP1 = N3.frac (87886307809266444009) (80799584205998174709481) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87886307809266444009 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 1 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP0 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87886307809266444009 : Int) * 80799584205998174709481 = (87886307809266444009 : Int) * 80799584205998174709481 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP0 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 0 q11EdgeS003G027082F03LogP0 q11EdgeS003G027082F03LogP1 q11EdgeS003G027082F03LogP0_exact hBridge19
theorem q11EdgeS003G027082F03LogP2_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F03LogP2 := by
  have hBridge1 : q11EdgeS003G027082F03LogP2 = N3.frac (7724003100345127940858746924971931992081) (6528572807862189685006019295445857478751289361) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP1 = N3.frac (87886307809266444009) (80799584205998174709481) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6528572807862189685006019295445857478751289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87886307809266444009 : Int) * (87886307809266444009 : Int) * (6528572807862189685006019295445857478751289361 : Int) = (7724003100345127940858746924971931992081 : Int) * 80799584205998174709481 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP1 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (7724003100345127940858746924971931992081) (6528572807862189685006019295445857478751289361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6528572807862189685006019295445857478751289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6528572807862189685006019295445857478751289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7724003100345127940858746924971931992081 : Int) * 6528572807862189685006019295445857478751289361 = (7724003100345127940858746924971931992081 : Int) * 6528572807862189685006019295445857478751289361 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP1 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 1 q11EdgeS003G027082F03LogP1 q11EdgeS003G027082F03LogP2 q11EdgeS003G027082F03LogP1_exact hBridge19
theorem q11EdgeS003G027082F03LogP3_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F03LogP3 := by
  have hBridge1 : q11EdgeS003G027082F03LogP3 = N3.frac (678834113996660242695382565210295763174851260232974417892729) (527505968333850937755139679615747732584761752071657642393570341131641) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP2 = N3.frac (7724003100345127940858746924971931992081) (6528572807862189685006019295445857478751289361) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (6528572807862189685006019295445857478751289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (527505968333850937755139679615747732584761752071657642393570341131641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7724003100345127940858746924971931992081 : Int) * (87886307809266444009 : Int) * (527505968333850937755139679615747732584761752071657642393570341131641 : Int) = (678834113996660242695382565210295763174851260232974417892729 : Int) * 6528572807862189685006019295445857478751289361 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP2 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (678834113996660242695382565210295763174851260232974417892729) (527505968333850937755139679615747732584761752071657642393570341131641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (527505968333850937755139679615747732584761752071657642393570341131641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (527505968333850937755139679615747732584761752071657642393570341131641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678834113996660242695382565210295763174851260232974417892729 : Int) * 527505968333850937755139679615747732584761752071657642393570341131641 = (678834113996660242695382565210295763174851260232974417892729 : Int) * 527505968333850937755139679615747732584761752071657642393570341131641 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP2 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 2 q11EdgeS003G027082F03LogP2 q11EdgeS003G027082F03LogP3 q11EdgeS003G027082F03LogP2_exact hBridge19
theorem q11EdgeS003G027082F03LogP4_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F03LogP4 := by
  have hBridge1 : q11EdgeS003G027082F03LogP4 = N3.frac (59660223894141148570298269116758738954776880075842772680298154014918541046710561) (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP3 = N3.frac (678834113996660242695382565210295763174851260232974417892729) (527505968333850937755139679615747732584761752071657642393570341131641) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (527505968333850937755139679615747732584761752071657642393570341131641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (678834113996660242695382565210295763174851260232974417892729 : Int) * (87886307809266444009 : Int) * (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 : Int) = (59660223894141148570298269116758738954776880075842772680298154014918541046710561 : Int) * 527505968333850937755139679615747732584761752071657642393570341131641 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP3 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (59660223894141148570298269116758738954776880075842772680298154014918541046710561) (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59660223894141148570298269116758738954776880075842772680298154014918541046710561 : Int) * 42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 = (59660223894141148570298269116758738954776880075842772680298154014918541046710561 : Int) * 42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP3 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 3 q11EdgeS003G027082F03LogP3 q11EdgeS003G027082F03LogP4 q11EdgeS003G027082F03LogP3_exact hBridge19
theorem q11EdgeS003G027082F03LogP5_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F03LogP5 := by
  have hBridge1 : q11EdgeS003G027082F03LogP5 = N3.frac (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049) (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP4 = N3.frac (59660223894141148570298269116758738954776880075842772680298154014918541046710561) (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59660223894141148570298269116758738954776880075842772680298154014918541046710561 : Int) * (87886307809266444009 : Int) * (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 : Int) = (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049 : Int) * 42622262907557595513755757460061026927035303897062613909592791945946897434051818819951788321 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP4 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049) (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049 : Int) * 3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 = (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049 : Int) * 3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP4 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 4 q11EdgeS003G027082F03LogP4 q11EdgeS003G027082F03LogP5 q11EdgeS003G027082F03LogP4_exact hBridge19
theorem q11EdgeS003G027082F03LogP6_exact : (q11EdgeS003G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F03LogP6 := by
  have hBridge1 : q11EdgeS003G027082F03LogP6 = N3.frac (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441) (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881) := rfl
  have hBridge2 : q11EdgeS003G027082F03LogP5 = N3.frac (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049) (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401) := rfl
  have hBridge3 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hInt4 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge8 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge10 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge9.trans hBridge8
  have hInt11 : (3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5243316801130241724174226513772311981319429900755092406496619286056234391963439752861987467135479049 : Int) * (87886307809266444009 : Int) * (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 : Int) = (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441 : Int) * 3443861120849392534496212665958975931771648942251899307397628071866056402380825590077786233090280094358740583771401 * 80799584205998174709481 := rfl
  have hBridge15 : (q11EdgeS003G027082F03LogP5 * (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441) (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441 : Int) * 278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 = (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441 : Int) * 278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 := rfl
  have hBridge19 : (q11EdgeS003G027082F03LogP5 * (q11EdgeS003G027082F03LogY ^ 2)) = q11EdgeS003G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03LogY ^ 2) 5 q11EdgeS003G027082F03LogP5 q11EdgeS003G027082F03LogP6 q11EdgeS003G027082F03LogP5_exact hBridge19
def q11EdgeS003G027082F03LogPositive : QI := ⟨((3883167924313 : Rat) / 1099511627776), ((3883167924315 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F03LogPositive_exact : logPos q11EdgeS003G027082F03LogArgument q11EdgeS003G027082F03LogK = q11EdgeS003G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082F03LogArgument q11EdgeS003G027082F03LogK q11EdgeS003G027082F03LogDown q11EdgeS003G027082F03LogUp q11EdgeS003G027082F03LogY q11EdgeS003G027082F03LogH0 q11EdgeS003G027082F03LogP6 q11EdgeS003G027082F03LogPositive
    q11EdgeS003G027082F03LogDown_exact q11EdgeS003G027082F03LogUp_exact q11EdgeS003G027082F03LogY_exact q11EdgeS003G027082F03LogH0_exact q11EdgeS003G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03LogDown = N3.frac (146813723219) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G027082F03LogUp = N3.frac (1174509785753) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F03LogY = N3.frac (9374769747) (284252676691) := rfl
  have hBridge7 : q11EdgeS003G027082F03LogH0 = N3.frac (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276) (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055) := rfl
  have hBridge8 : q11EdgeS003G027082F03LogP6 = N3.frac (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441) (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (146813723219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146813723218 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (284252676691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284252676690 rfl
  have hInt15 : (0 : Int) * 284252676691 ≤ (9374769747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9374769747 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9374769747 : Int) * (189481081578088637736080181212560477856582315982472975622227375099718466933076769888693648153326496445653123791924276 : Int) * (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) = (1776341511207104379132647053197789744217751300687682234108325696840061792021427975981005770058867656292211934580577625559678172 : Int) * 284252676691 * 189412361646716589397291696627743676247440691823854461906869543952633102130945407454278242819965405189730732107427055 := rfl
  have hBridge21 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0) = N3.frac (1776341511207104379132647053197789744217751300687682234108325696840061792021427975981005770058867656292211934580577625559678172) (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1776341511207104379132647053197789744217751300687682234108325696840061792021427975981005770058867656292211934580577625559678172 : Int) * (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) = (3552683022414208758265294106395579488435502601375364468216651393680123584042855951962011540117735312584423869161155251119356344 : Int) * 1 * 53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) = N3.frac (3552683022414208758265294106395579488435502601375364468216651393680123584042855951962011540117735312584423869161155251119356344) (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79096873701815938753785326108671779461253988920349418698787474066453457794543838892952340500038362602054136667629122140369146164672099575000084396771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9374769747 : Int) * (460815754325630713618301145070010441658621662727661854773952092840176454343074362885293935501351500369535926424951067441 : Int) * (79096873701815938753785326108671779461253988920349418698787474066453457794543838892952340500038362602054136667629122140369146164672099575000084396771 : Int) = (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 284252676691 * 278262546627833748287921855981815900223290076840141957369820439347095308280232270781900541860668668520580916958219624719520267536491352881 := rfl
  have hBridge31 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) = N3.frac (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427) (79096873701815938753785326108671779461253988920349418698787474066453457794543838892952340500038362602054136667629122140369146164672099575000084396771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (284252676691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9374769747 : Int) * (9374769747 : Int) * (80799584205998174709481 : Int) = (87886307809266444009 : Int) * 284252676691 * 284252676691 := rfl
  have hBridge36 : (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) = N3.frac (87886307809266444009) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082F03LogY ^ 2) = (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogY) := pow_two q11EdgeS003G027082F03LogY
  have hBridge38 : (q11EdgeS003G027082F03LogY ^ 2) = N3.frac (87886307809266444009) (80799584205998174709481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 80799584205998174709481 - (87886307809266444009 : Int) * 1) * (80799584205998174709481 : Int) = (80711697898188908265472 : Int) * 1 * 80799584205998174709481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2)) = N3.frac (80711697898188908265472) (80799584205998174709481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79096873701815938753785326108671779461253988920349418698787474066453457794543838892952340500038362602054136667629122140369146164672099575000084396771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (80799584205998174709481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79010839444867467733565290883833328228745587776853699329023789181572856354385187841073523544727073278547209790165156238139092825772760606313075965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (80711697898188908265472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 80799584205998174709481 * (79010839444867467733565290883833328228745587776853699329023789181572856354385187841073523544727073278547209790165156238139092825772760606313075965952 : Int) = (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 79096873701815938753785326108671779461253988920349418698787474066453457794543838892952340500038362602054136667629122140369146164672099575000084396771 * (80711697898188908265472 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))) = N3.frac (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427) (79010839444867467733565290883833328228745587776853699329023789181572856354385187841073523544727073278547209790165156238139092825772760606313075965952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79010839444867467733565290883833328228745587776853699329023789181572856354385187841073523544727073278547209790165156238139092825772760606313075965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * (39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 : Int) = (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 1 * 79010839444867467733565290883833328228745587776853699329023789181572856354385187841073523544727073278547209790165156238139092825772760606313075965952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2)))) = N3.frac (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427) (39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G027082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G027082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G027082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1174509785753 : Int) * 137438953472 - (146813723219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1174509785752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (146813723219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1174509785752 : Int) = (1 : Int) * 1099511627776 * (146813723219 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) / q11EdgeS003G027082F03LogDown) = N3.frac (1) (1174509785752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3552683022414208758265294106395579488435502601375364468216651393680123584042855951962011540117735312584423869161155251119356344 : Int) * 39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 - (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005) * (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) = (143371539416560155316072821971375648463495525462946529369913559421390012135288655127278421699340411140100725858605121495598582452329511237626666768699 : Int) * 53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 * 39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) = N3.frac (143371539416560155316072821971375648463495525462946529369913559421390012135288655127278421699340411140100725858605121495598582452329511237626666768699) (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((143371539416560155316072821971375648463495525462946529369913559421390012135288655127278421699340411140100725858605121495598582452329511237626666768699 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) * (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Int) = (146364514755500127991187757434539772790016965472891568816472003139470741253711579933411712562021622352684720326501352182337058597045313677697722096879495446102191631 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogK : Rat) * L2.lo)) = N3.frac (146364514755500127991187757434539772790016965472891568816472003139470741253711579933411712562021622352684720326501352182337058597045313677697722096879495446102191631) (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3552683022414208758265294106395579488435502601375364468216651393680123584042855951962011540117735312584423869161155251119356344 : Int) * 39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 + (4320041592592907200722870480337792085435354865458121856180753603585421530317180296148353217740639323277384723478249133001243507427 : Int) * 53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005) * (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) = (143371539416560155791277397156595440543011278300103658767802594621783416315171551521674790034230243716419579810075447056110902034936915867763452585669 : Int) * 53840970796442899047654555192544878185183535089203469481851163829082431398172008051272214721059218441201343307079195744781275005 * 39505419722433733866782645441916664114372793888426849664511894590786428177192593920536761772363536639273604895082578119069546412886380303156537982976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) = N3.frac (143371539416560155791277397156595440543011278300103658767802594621783416315171551521674790034230243716419579810075447056110902034936915867763452585669) (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1174509785752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((143371539416560155791277397156595440543011278300103658767802594621783416315171551521674790034230243716419579810075447056110902034936915867763452585669 : Int) * 1174509785752 + (1 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) * (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) = (143371539418410117461322303752924287423470536178644995687528973374697694828655128934021288664333146543783092655549686003752291082983459378320710477509 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 * 1174509785752 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) / q11EdgeS003G027082F03LogDown)) = N3.frac (143371539418410117461322303752924287423470536178644995687528973374697694828655128934021288664333146543783092655549686003752291082983459378320710477509) (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((143371539418410117461322303752924287423470536178644995687528973374697694828655128934021288664333146543783092655549686003752291082983459378320710477509 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680) * (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Int) = (146364514755535413219079936393532118900806078292796383516580873307634518916963594948426535230358885435796101404922840697884886317244930245756464028267468365249073649 : Int) * 2172798084733855362673045499305416526290503663863476731548154202493253549745592665629521897479994515160048269229541796548825052708750916673609589063680 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) / q11EdgeS003G027082F03LogDown)) + ((q11EdgeS003G027082F03LogK : Rat) * L2.hi)) = N3.frac (146364514755535413219079936393532118900806078292796383516580873307634518916963594948426535230358885435796101404922840697884886317244930245756464028267468365249073649) (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3883167924313 : Int) * 41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 ≤ (146364514755500127991187757434539772790016965472891568816472003139470741253711579933411712562021622352684720326501352182337058597045313677697722096879495446102191631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16901564306489821092226150120713202390603177622481151180035916368563344084576106219684140289241023836782370324367071803660697161530254550723531261399994641894342656 rfl
  have hInt114 : (146364514755500127991187757434539772790016965472891568816472003139470741253711579933411712562021622352684720326501352182337058597045313677697722096879495446102191631 : Int) * 1099511627776 < ((3883167924313 : Int)+1) * 41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24541270256457554447039396664744723907357173632239092875676863677770990284045580060175820218723959438822798384997662780171567790342588555996622338600005358105657343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogK : Rat) * L2.lo))) = N3.frac (3883167924313) 1099511627776 := root129_rdn_cert (3883167924313 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3883167924315 : Int)-1) * 41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 < (146364514755535413219079936393532118900806078292796383516580873307634518916963594948426535230358885435796101404922840697884886317244930245756464028267468365249073649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14255248099719250174132228334175548565095170664118030138325167805801616586895172771312087649823024807834347961884278237323920606983440811099588981594679488098074623 rfl
  have hInt118 : (146364514755535413219079936393532118900806078292796383516580873307634518916963594948426535230358885435796101404922840697884886317244930245756464028267468365249073649 : Int) * 1099511627776 ≤ (3883167924315 : Int) * 41442834562947375539265546785457926297960351254720244055712780046334334368621686279859960507964983275605168709364734583832264951872843106720153600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27187586463228125365133318451282377732865180590602213917387612240532717781726513508547872858141958467770820747480456346508344344889402295620564618405320511901925376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) / q11EdgeS003G027082F03LogDown)) + ((q11EdgeS003G027082F03LogK : Rat) * L2.hi))) = N3.frac (3883167924315) 1099511627776 := root129_rup_cert (3883167924315 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082F03LogPositive.lo = N3.frac (3883167924313) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G027082F03LogPositive.hi = N3.frac (3883167924315) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3883167924313 : Int) * 1099511627776 = (3883167924313 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogK : Rat) * L2.lo))) = q11EdgeS003G027082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3883167924315 : Int) * 1099511627776 = (3883167924315 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F03LogY * q11EdgeS003G027082F03LogP6) / ((1 : Rat) - (q11EdgeS003G027082F03LogY ^ 2))))) + ((q11EdgeS003G027082F03LogUp - q11EdgeS003G027082F03LogDown) / q11EdgeS003G027082F03LogDown)) + ((q11EdgeS003G027082F03LogK : Rat) * L2.hi))) = q11EdgeS003G027082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082F03LogValue : QI := ⟨((3883167924313 : Rat) / 1099511627776), ((3883167924315 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F03LogValue_exact : logI q11EdgeS003G027082F03LogArgument = q11EdgeS003G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082F03LogArgument q11EdgeS003G027082F03LogK q11EdgeS003G027082F03LogPositive q11EdgeS003G027082F03LogValue q11EdgeS003G027082F03LogK_exact q11EdgeS003G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03LogArgument = N3.frac (565556439140783842474970615441560441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (565556439140783842474970615441560441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565556439140783842474970615441560440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F03LogPositive.lo = N3.frac (3883167924313) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082F03LogPositive.hi = N3.frac (3883167924315) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082F03LogValue.lo = N3.frac (3883167924313) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082F03LogValue.hi = N3.frac (3883167924315) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3883167924313 : Int) * 1099511627776 = (3883167924313 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082F03LogPositive.lo = q11EdgeS003G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3883167924315 : Int) * 1099511627776 = (3883167924315 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082F03LogPositive.hi = q11EdgeS003G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082F03AtanMagnitude : Rat := ((750452144839226229 : Rat) / 48764920250000000)
def q11EdgeS003G027082F03AtanReduced : Rat := ((48764920250000000 : Rat) / 750452144839226229)
def q11EdgeS003G027082F03AtanRatio : Rat := ((48764920250000000 : Rat) / 750452144839226229)
def q11EdgeS003G027082F03AtanDown : Rat := ((35723528283 : Rat) / 549755813888)
def q11EdgeS003G027082F03AtanUp : Rat := ((71447056567 : Rat) / 1099511627776)
def q11EdgeS003G027082F03AtanIndex : Nat := 0
theorem q11EdgeS003G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082F03AtanArgument = q11EdgeS003G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082F03AtanArgument = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (750452144839226229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750452144839226229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082F03AtanMagnitude = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (750452144839226229 : Int) * 48764920250000000 = (750452144839226229 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082F03AtanArgument = q11EdgeS003G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082F03AtanMagnitude = q11EdgeS003G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G027082F03AtanMagnitude = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (750452144839226229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701687224589226228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (750452144839226229 : Int) = (48764920250000000 : Int) * 1 * (750452144839226229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082F03AtanMagnitude) = N3.frac (48764920250000000) (750452144839226229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082F03AtanReduced = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hInt14 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 750452144839226229 = (48764920250000000 : Int) * 750452144839226229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082F03AtanMagnitude) = q11EdgeS003G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082F03AtanIndex_exact : atIdx q11EdgeS003G027082F03AtanReduced = q11EdgeS003G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G027082F03AtanReduced = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (750452144839226229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750452144839226228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48764920250000000 : Int) * 8 < (1 : Int) * 750452144839226229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360332782839226228 rfl
  have hBridge13 : q11EdgeS003G027082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G027082F03AtanIndex]
theorem q11EdgeS003G027082F03AtanRatio_exact : (q11EdgeS003G027082F03AtanReduced - (q11EdgeS003G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082F03AtanReduced * ((q11EdgeS003G027082F03AtanIndex : Rat) / 4)) = q11EdgeS003G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G027082F03AtanReduced = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G027082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G027082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G027082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 1 - (0 : Int) * 750452144839226229) * (750452144839226229 : Int) = (48764920250000000 : Int) * 750452144839226229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G027082F03AtanReduced - ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (48764920250000000) (750452144839226229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 750452144839226229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G027082F03AtanReduced * ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082F03AtanReduced * ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48764920250000000 : Int) * 1 * (750452144839226229 : Int) = (48764920250000000 : Int) * 750452144839226229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F03AtanReduced - ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F03AtanReduced * ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48764920250000000) (750452144839226229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082F03AtanRatio = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hInt35 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (750452144839226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48764920250000000 : Int) * 750452144839226229 = (48764920250000000 : Int) * 750452144839226229 := rfl
  have hBridge38 : ((q11EdgeS003G027082F03AtanReduced - ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F03AtanReduced * ((q11EdgeS003G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082F03AtanDown_exact : rdn q11EdgeS003G027082F03AtanRatio = q11EdgeS003G027082F03AtanDown := by
  have hBridge1 : q11EdgeS003G027082F03AtanRatio = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hInt2 : 0 < (750452144839226229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71447056566 : Int) * 750452144839226229 ≤ (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40103504966130386 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 < ((71447056566 : Int)+1) * 750452144839226229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710348639873095842 rfl
  have hBridge5 : (rdn q11EdgeS003G027082F03AtanRatio) = N3.frac (71447056566) 1099511627776 := root129_rdn_cert (71447056566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71447056566 : Int) * 549755813888 = (35723528283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082F03AtanRatio) = q11EdgeS003G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082F03AtanUp_exact : rup q11EdgeS003G027082F03AtanRatio = q11EdgeS003G027082F03AtanUp := by
  have hBridge1 : q11EdgeS003G027082F03AtanRatio = N3.frac (48764920250000000) (750452144839226229) := rfl
  have hInt2 : 0 < (750452144839226229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71447056567 : Int)-1) * 750452144839226229 < (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40103504966130385 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 ≤ (71447056567 : Int) * 750452144839226229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 710348639873095843 rfl
  have hBridge5 : (rup q11EdgeS003G027082F03AtanRatio) = N3.frac (71447056567) 1099511627776 := root129_rup_cert (71447056567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F03AtanUp = N3.frac (71447056567) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71447056567 : Int) * 1099511627776 = (71447056567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082F03AtanRatio) = q11EdgeS003G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082F03AtanH0 : Rat := ((969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G027082F03AtanH1 : Rat := ((3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G027082F03AtanH2 : Rat := ((2119347490040622118223531962283479498203654172997251096488411414983061893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G027082F03AtanH3 : Rat := ((1001493907928729517265451367553115268337243142295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G027082F03AtanH4 : Rat := ((3313060469683353522089183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F03AtanP1 : Rat := ((1276170472986300928089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G027082F03AtanP2 : Rat := ((1628611076122079026839543896765222749191921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G027082F03AtanP3 : Rat := ((2078385367325442137178352974235637674886386243623519757080768969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G027082F03AtanP4 : Rat := ((2652374037267516286531268218914174760989785023018510998412290272009273631458491670241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G027082F03AtanP5 : Rat := ((3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G027082F03AtanP6 : Rat := ((4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G027082F03AtanH6_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 6 0 = q11EdgeS003G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082F03AtanH5_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 5 1 = q11EdgeS003G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1276170472986300928089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH6)) = q11EdgeS003G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 5 0 q11EdgeS003G027082F03AtanH6 q11EdgeS003G027082F03AtanH5 q11EdgeS003G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c76f6e7e2d84a60 : q11EdgeS003G027082F03AtanH4 = N3.frac (3313060469683353522089183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanH4_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 4 2 = q11EdgeS003G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH4 = N3.frac (3313060469683353522089183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c76f6e7e2d84a60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1276170472986300928089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1276170472986300928089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH5) = N3.frac (-1276170472986300928089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1276170472986300928089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313060469683353522089183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH5)) = N3.frac (3313060469683353522089183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313060469683353522089183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313060469683353522089183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH5)) = q11EdgeS003G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 4 1 q11EdgeS003G027082F03AtanH5 q11EdgeS003G027082F03AtanH4 q11EdgeS003G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e0a00082621439fa : q11EdgeS003G027082F03AtanH3 = N3.frac (1001493907928729517265451367553115268337243142295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanH3_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 3 3 = q11EdgeS003G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH3 = N3.frac (1001493907928729517265451367553115268337243142295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0a00082621439fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH4 = N3.frac (3313060469683353522089183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c76f6e7e2d84a60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1276170472986300928089 : Int) * (3313060469683353522089183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-469781105180891285654564991332758239458640143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH4) = N3.frac (-469781105180891285654564991332758239458640143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-469781105180891285654564991332758239458640143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001493907928729517265451367553115268337243142295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH4)) = N3.frac (1001493907928729517265451367553115268337243142295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001493907928729517265451367553115268337243142295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001493907928729517265451367553115268337243142295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH4)) = q11EdgeS003G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 3 2 q11EdgeS003G027082F03AtanH4 q11EdgeS003G027082F03AtanH3 q11EdgeS003G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7cb6818cc703f273 : q11EdgeS003G027082F03AtanH2 = N3.frac (2119347490040622118223531962283479498203654172997251096488411414983061893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanH2_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 2 4 = q11EdgeS003G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH2 = N3.frac (2119347490040622118223531962283479498203654172997251096488411414983061893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7cb6818cc703f273
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH3 = N3.frac (1001493907928729517265451367553115268337243142295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0a00082621439fa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1276170472986300928089 : Int) * (1001493907928729517265451367553115268337243142295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1278076954174305661274568659568868230257478086245592500329209189424255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH3) = N3.frac (-1278076954174305661274568659568868230257478086245592500329209189424255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1278076954174305661274568659568868230257478086245592500329209189424255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2119347490040622118223531962283479498203654172997251096488411414983061893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH3)) = N3.frac (2119347490040622118223531962283479498203654172997251096488411414983061893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2119347490040622118223531962283479498203654172997251096488411414983061893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2119347490040622118223531962283479498203654172997251096488411414983061893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH3)) = q11EdgeS003G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 2 3 q11EdgeS003G027082F03AtanH3 q11EdgeS003G027082F03AtanH2 q11EdgeS003G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77949691aaeeb006 : q11EdgeS003G027082F03AtanH1 = N3.frac (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanH1_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 1 5 = q11EdgeS003G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH1 = N3.frac (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77949691aaeeb006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH2 = N3.frac (2119347490040622118223531962283479498203654172997251096488411414983061893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7cb6818cc703f273
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1276170472986300928089 : Int) * (2119347490040622118223531962283479498203654172997251096488411414983061893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2704648688787470424157122865329204883384631670869139705666520057301415035426079161280829212477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH2) = N3.frac (-2704648688787470424157122865329204883384631670869139705666520057301415035426079161280829212477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2704648688787470424157122865329204883384631670869139705666520057301415035426079161280829212477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH2)) = N3.frac (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH2)) = q11EdgeS003G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 1 4 q11EdgeS003G027082F03AtanH2 q11EdgeS003G027082F03AtanH1 q11EdgeS003G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3fdb02c2b2e1c5a : q11EdgeS003G027082F03AtanH0 = N3.frac (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanH0_exact : hsum (-q11EdgeS003G027082F03AtanDown ^ 2) 0 6 = q11EdgeS003G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge8 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (-1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F03AtanH0 = N3.frac (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3fdb02c2b2e1c5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F03AtanH1 = N3.frac (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77949691aaeeb006
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1276170472986300928089 : Int) * (3204210307174068767329416744198065370201569703062827410686168482841980889368513214699127838419529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1363039527751303974907121248673086760590200174588895955161798765885390461314287371552063176112000253959908627880750027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH1) = N3.frac (-1363039527751303974907121248673086760590200174588895955161798765885390461314287371552063176112000253959908627880750027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1363039527751303974907121248673086760590200174588895955161798765885390461314287371552063176112000253959908627880750027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH1)) = N3.frac (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F03AtanDown ^ 2)) * q11EdgeS003G027082F03AtanH1)) = q11EdgeS003G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F03AtanDown ^ 2) 0 5 q11EdgeS003G027082F03AtanH1 q11EdgeS003G027082F03AtanH0 q11EdgeS003G027082F03AtanH1_exact hBridge33
theorem q11EdgeS003G027082F03AtanP0_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3dee9940efc6aee : q11EdgeS003G027082F03AtanP1 = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP1_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP1 = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3dee9940efc6aee
  have hBridge2 : q11EdgeS003G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP0 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1276170472986300928089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1276170472986300928089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP0 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 0 q11EdgeS003G027082F03AtanP0 q11EdgeS003G027082F03AtanP1 q11EdgeS003G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa33eee5de89341f : q11EdgeS003G027082F03AtanP2 = N3.frac (1628611076122079026839543896765222749191921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP2_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP2 = N3.frac (1628611076122079026839543896765222749191921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aa33eee5de89341f
  have hBridge2 : q11EdgeS003G027082F03AtanP1 = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3dee9940efc6aee
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1276170472986300928089 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1628611076122079026839543896765222749191921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP1 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (1628611076122079026839543896765222749191921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1628611076122079026839543896765222749191921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1628611076122079026839543896765222749191921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP1 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 1 q11EdgeS003G027082F03AtanP1 q11EdgeS003G027082F03AtanP2 q11EdgeS003G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_122ed1d4a6ba8317 : q11EdgeS003G027082F03AtanP3 = N3.frac (2078385367325442137178352974235637674886386243623519757080768969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP3_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP3 = N3.frac (2078385367325442137178352974235637674886386243623519757080768969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_122ed1d4a6ba8317
  have hBridge2 : q11EdgeS003G027082F03AtanP2 = N3.frac (1628611076122079026839543896765222749191921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aa33eee5de89341f
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1628611076122079026839543896765222749191921 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2078385367325442137178352974235637674886386243623519757080768969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP2 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (2078385367325442137178352974235637674886386243623519757080768969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2078385367325442137178352974235637674886386243623519757080768969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2078385367325442137178352974235637674886386243623519757080768969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP2 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 2 q11EdgeS003G027082F03AtanP2 q11EdgeS003G027082F03AtanP3 q11EdgeS003G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_680c11b4dbfbe80b : q11EdgeS003G027082F03AtanP4 = N3.frac (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP4_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP4 = N3.frac (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_680c11b4dbfbe80b
  have hBridge2 : q11EdgeS003G027082F03AtanP3 = N3.frac (2078385367325442137178352974235637674886386243623519757080768969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_122ed1d4a6ba8317
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2078385367325442137178352974235637674886386243623519757080768969 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP3 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP3 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 3 q11EdgeS003G027082F03AtanP3 q11EdgeS003G027082F03AtanP4 q11EdgeS003G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_736a46b994aaedbb : q11EdgeS003G027082F03AtanP5 = N3.frac (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP5_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP5 = N3.frac (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_736a46b994aaedbb
  have hBridge2 : q11EdgeS003G027082F03AtanP4 = N3.frac (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_680c11b4dbfbe80b
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2652374037267516286531268218914174760989785023018510998412290272009273631458491670241 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP4 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP4 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 4 q11EdgeS003G027082F03AtanP4 q11EdgeS003G027082F03AtanP5 q11EdgeS003G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03ae352fd75542a6 : q11EdgeS003G027082F03AtanP6 = N3.frac (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanP6_exact : (q11EdgeS003G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G027082F03AtanP6 = N3.frac (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03ae352fd75542a6
  have hBridge2 : q11EdgeS003G027082F03AtanP5 = N3.frac (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_736a46b994aaedbb
  have hBridge3 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35723528283 : Int) * (35723528283 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1276170472986300928089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F03AtanDown ^ 2) = (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanDown) := pow_two q11EdgeS003G027082F03AtanDown
  have hBridge10 : (q11EdgeS003G027082F03AtanDown ^ 2) = N3.frac (1276170472986300928089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3384881429676270824246414992668014427056061730605828766032753352991979019382350204741791004790774042299449 : Int) * (1276170472986300928089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F03AtanP5 * (q11EdgeS003G027082F03AtanDown ^ 2)) = N3.frac (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F03AtanP5 * (q11EdgeS003G027082F03AtanDown ^ 2)) = q11EdgeS003G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F03AtanDown ^ 2) 5 q11EdgeS003G027082F03AtanP5 q11EdgeS003G027082F03AtanP6 q11EdgeS003G027082F03AtanP5_exact hBridge19
def q11EdgeS003G027082F03AtanSeries : QI := ⟨((136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Rat) / (5005 * 2 ^ 507)), ((136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G027082F03AtanShifted : QI := ⟨((136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Rat) / (5005 * 2 ^ 507)), ((136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G027082F03AtanPositive : QI := ⟨((60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G027082F03AtanValue : QI := ⟨((206970259649 : Rat) / 137438953472), ((827881038597 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b958a4f0c55dbbf2 : q11EdgeS003G027082F03AtanSeries.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c5bf6cf95d1b108 : q11EdgeS003G027082F03AtanSeries.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanSeries_exact : atser q11EdgeS003G027082F03AtanRatio = q11EdgeS003G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082F03AtanRatio q11EdgeS003G027082F03AtanDown q11EdgeS003G027082F03AtanUp q11EdgeS003G027082F03AtanH0 q11EdgeS003G027082F03AtanP6 q11EdgeS003G027082F03AtanSeries
    q11EdgeS003G027082F03AtanDown_exact q11EdgeS003G027082F03AtanUp_exact q11EdgeS003G027082F03AtanH0_exact q11EdgeS003G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03AtanDown = N3.frac (35723528283) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082F03AtanUp = N3.frac (71447056567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F03AtanH0 = N3.frac (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3fdb02c2b2e1c5a
  have hBridge7 : q11EdgeS003G027082F03AtanP6 = N3.frac (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03ae352fd75542a6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35723528283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35723528283 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (35723528283 : Int) * (969502393151408663815648426818865557396574575449679709943084150714729193988376982093695457344252321135515405053279196213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (34634046162180532903109555273448199457631091693395350561443002978306663026129578693090314226426017861572983248203020487810611992279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) = N3.frac (34634046162180532903109555273448199457631091693395350561443002978306663026129578693090314226426017861572983248203020487810611992279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35723528283 : Int) * (4319685735112513040539303566275768621978450628878612619229000822118474748007286541044256191192044007435848078854564692353322961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) = N3.frac (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat)) = N3.frac (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((34634046162180532903109555273448199457631091693395350561443002978306663026129578693090314226426017861572983248203020487810611992279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) - ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat))) = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((34634046162180532903109555273448199457631091693395350561443002978306663026129578693090314226426017861572983248203020487810611992279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (154314415531963505790912136522975185344811116457264254476827920522779584637259598639079726400746839584215181153052256030937126626316805963 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (136077476090351318430270547031068569298189226027622293873576063668946383334636388493943758762468194862450952068723892620632793765290356671231520497838544843 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) + ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat))) = N3.frac (136077476090351318430270547031068569298189226027622293873576063668946383334636388493943758762468194862450952068723892620632793765290356671231520497838544843) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71447056567 : Int) * 549755813888 - (35723528283 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G027082F03AtanUp - q11EdgeS003G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((136077476090351318430270547031068569298189226027622293873576063668946383334636388493943758762468194862450952068723892620632793765290356671231520497838544843 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) + ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F03AtanUp - q11EdgeS003G027082F03AtanDown)) = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082F03AtanSeries.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b958a4f0c55dbbf2
  have hBridge52 : q11EdgeS003G027082F03AtanSeries.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c5bf6cf95d1b108
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) - ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat))) = q11EdgeS003G027082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanH0) + ((q11EdgeS003G027082F03AtanDown * q11EdgeS003G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F03AtanUp - q11EdgeS003G027082F03AtanDown)) = q11EdgeS003G027082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bfdc319aa06c1dba : q11EdgeS003G027082F03AtanShifted.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7e734bd3b1c1807 : q11EdgeS003G027082F03AtanShifted.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanShifted_exact : atanS q11EdgeS003G027082F03AtanReduced = q11EdgeS003G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082F03AtanReduced q11EdgeS003G027082F03AtanRatio q11EdgeS003G027082F03AtanIndex q11EdgeS003G027082F03AtanSeries q11EdgeS003G027082F03AtanShifted
    q11EdgeS003G027082F03AtanIndex_exact q11EdgeS003G027082F03AtanRatio_exact q11EdgeS003G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03AtanSeries.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b958a4f0c55dbbf2
  have hBridge5 : q11EdgeS003G027082F03AtanSeries.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c5bf6cf95d1b108
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G027082F03AtanSeries.lo) = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G027082F03AtanSeries.hi) = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G027082F03AtanShifted.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfdc319aa06c1dba
  have hBridge17 : q11EdgeS003G027082F03AtanShifted.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e734bd3b1c1807
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G027082F03AtanSeries.lo) = q11EdgeS003G027082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G027082F03AtanSeries.hi) = q11EdgeS003G027082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G027082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c6723b395537069a : q11EdgeS003G027082F03AtanPositive.lo = N3.frac (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b645725d4a8b24f : q11EdgeS003G027082F03AtanPositive.hi = N3.frac (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F03AtanPositive_exact : atanP q11EdgeS003G027082F03AtanMagnitude = q11EdgeS003G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082F03AtanMagnitude q11EdgeS003G027082F03AtanReduced q11EdgeS003G027082F03AtanShifted q11EdgeS003G027082F03AtanPositive
    q11EdgeS003G027082F03AtanReduced_exact q11EdgeS003G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03AtanMagnitude = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (750452144839226229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701687224589226228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082F03AtanShifted.lo = N3.frac (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfdc319aa06c1dba
  have hBridge24 : q11EdgeS003G027082F03AtanShifted.hi = N3.frac (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e734bd3b1c1807
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (136077476092258587899793440233957350320542106564764839491744786887946637312044223644431176600444529340702023518388801530576963705181923702270929417267009483 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F03AtanShifted.hi) = N3.frac (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (136077476090351199608170587419169110295844103336729578369016391575470436177137585953663588072577242771061623493657412774943305915053212849644018233897953333 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F03AtanShifted.lo) = N3.frac (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082F03AtanPositive.lo = N3.frac (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6723b395537069a
  have hBridge46 : q11EdgeS003G027082F03AtanPositive.hi = N3.frac (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b645725d4a8b24f
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F03AtanShifted.hi) = q11EdgeS003G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F03AtanShifted.lo) = q11EdgeS003G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082F03AtanValue_exact : atanI q11EdgeS003G027082F03AtanArgument = q11EdgeS003G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082F03AtanArgument q11EdgeS003G027082F03AtanMagnitude q11EdgeS003G027082F03AtanPositive q11EdgeS003G027082F03AtanValue
    q11EdgeS003G027082F03AtanMagnitude_exact q11EdgeS003G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03AtanArgument = N3.frac (750452144839226229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (750452144839226229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750452144839226229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F03AtanPositive.lo = N3.frac (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6723b395537069a
  have hBridge10 : q11EdgeS003G027082F03AtanPositive.hi = N3.frac (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b645725d4a8b24f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1655762077192 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285440918812359183751491618782837178552709470782625529853098905690186917193598899673683816942453417241622158891175664099134532493190255017402009237171749133473697234944 rfl
  have hInt13 : (60233773395960296586920968970324397345616648022863562771840960812355529406967205688771428052376333969617691306245067908117295842577234413996070148419749033518178086295969 : Int) * 1099511627776 < ((1655762077192 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39712898906676386078494637367111044063742928811555116831875107386597776097956294037803774220389456510835008344181183113735661290290394686955032757815628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G027082F03AtanPositive.lo) = N3.frac (1655762077192) 1099511627776 := root129_rdn_cert (1655762077192 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1655762077194 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 287933018751302833196924465943870989238298064540431565816153111842927891361323376729302082145415825487517877397939351596315774437017252899719207636743023354471207927807 rfl
  have hInt17 : (60233773395996677131623654853083513740855986944694949847782213389457453278361926082926036288775235720255556197001097513063801923523701074916854829731105315581250709349983 : Int) * 1099511627776 ≤ (1655762077194 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39710406806737442429049204519950010253057340217797310795912053180445035123788569560748155955186494102589112625674419426238480048346567689072715559416056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G027082F03AtanPositive.hi) = N3.frac (1655762077194) 1099511627776 := root129_rup_cert (1655762077194 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082F03AtanValue.lo = N3.frac (206970259649) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G027082F03AtanValue.hi = N3.frac (827881038597) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655762077192 : Int) * 137438953472 = (206970259649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082F03AtanPositive.lo) = q11EdgeS003G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655762077194 : Int) * 549755813888 = (827881038597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082F03AtanPositive.hi) = q11EdgeS003G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082F03 : EV := ⟨⟨((1385156483429 : Rat) / 274877906944), ((1385156483431 : Rat) / 274877906944)⟩, ⟨((3883167924313 : Rat) / 2199023255552), ((3883167924315 : Rat) / 2199023255552)⟩, ⟨((206970259649 : Rat) / 137438953472), ((827881038597 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G027082F03AtU_exact : edge q11EdgeS003G027082F03U q11EdgeS003G027082Y = q11EdgeS003G027082F03 := by
  refine q11Edge082_exact q11EdgeS003G027082F03U q11EdgeS003G027082Y q11EdgeS003G027082F03LogArgument q11EdgeS003G027082F03AtanArgument q11EdgeS003G027082F03LogValue q11EdgeS003G027082F03AtanValue q11EdgeS003G027082F03
    q11EdgeS003G027082F03LogArgument_exact q11EdgeS003G027082F03AtanArgument_exact q11EdgeS003G027082F03LogValue_exact q11EdgeS003G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F03U = N3.frac (750452144839226229) (128627722502605000) := rfl
  have hBridge5 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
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
  have hInt17 : 0 < (128627722502605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128627722502604999 rfl
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (750452144839226229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750452144839226229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082F03LogValue.lo = N3.frac (3883167924313) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082F03LogValue.hi = N3.frac (3883167924315) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3883167924313 : Int) * (2199023255552 : Int) = (3883167924313 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) = N3.frac (3883167924313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3883167924315 : Int) * (2199023255552 : Int) = (3883167924315 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) = N3.frac (3883167924315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082F03AtanValue.lo = N3.frac (206970259649) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G027082F03AtanValue.hi = N3.frac (827881038597) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3883167924313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1684144668761 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (1684144668761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (750452144839226229 : Int) * (1684144668761 : Int) * (282855353091917695900712960000 : Int) = (1263869978891240653038748132269 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (1263869978891240653038748132269) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (220980744603060699922432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (206970259649 : Int) * (220980744603060699922432 : Int) = (126161102573815974903125 : Int) * 25725544500521 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.lo) = N3.frac (126161102573815974903125) (220980744603060699922432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (220980744603060699922432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1263869978891240653038748132269 : Int) * 220980744603060699922432 + (126161102573815974903125 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (1425356190185725100914748132269 : Int) * 282855353091917695900712960000 * 220980744603060699922432 := rfl
  have hBridge57 : ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.lo)) = N3.frac (1425356190185725100914748132269) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3883167924315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1684144668763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (1684144668763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (750452144839226229 : Int) * (1684144668763 : Int) * (282855353091917695900712960000 : Int) = (1263869978892741557328426584727 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (1263869978892741557328426584727) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (827881038597 : Int) * (883922978412242799689728 : Int) = (504644410295873461115625 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.hi) = N3.frac (504644410295873461115625) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1263869978892741557328426584727 : Int) * 883922978412242799689728 + (504644410295873461115625 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (1425356190187421064885426584727 : Int) * 282855353091917695900712960000 * 883922978412242799689728 := rfl
  have hBridge77 : ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.hi)) = N3.frac (1425356190187421064885426584727) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5540625933716 : Int) * 282855353091917695900712960000 ≤ (1425356190185725100914748132269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229090042725495886041782943744 rfl
  have hInt80 : (1425356190185725100914748132269 : Int) * 1099511627776 < ((5540625933716 : Int)+1) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53765310366421809858930016255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.lo))) = N3.frac (5540625933716) 1099511627776 := root129_rdn_cert (5540625933716 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5540625933724 : Int)-1) * 282855353091917695900712960000 < (1425356190187421064885426584727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113834677132185611921000497151 rfl
  have hInt84 : (1425356190187421064885426584727 : Int) * 1099511627776 ≤ (5540625933724 : Int) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169020675959732083979712462848 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.hi))) = N3.frac (5540625933724) 1099511627776 := root129_rup_cert (5540625933724 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082F03.g.lo = N3.frac (1385156483429) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5540625933716 : Int) * 274877906944 = (1385156483429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.lo))) = q11EdgeS003G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082F03.g.hi = N3.frac (1385156483431) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5540625933724 : Int) * 274877906944 = (1385156483431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F03AtanValue.hi))) = q11EdgeS003G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082F03.l.lo = N3.frac (3883167924313) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3883167924313 : Int) * 2199023255552 = (3883167924313 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.lo) = q11EdgeS003G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082F03.l.hi = N3.frac (3883167924315) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3883167924315 : Int) * 2199023255552 = (3883167924315 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F03LogValue.hi) = q11EdgeS003G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082F03.a.lo = N3.frac (206970259649) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206970259649 : Int) * 137438953472 = (206970259649 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G027082F03AtanValue.lo = q11EdgeS003G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082F03.a.hi = N3.frac (827881038597) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (827881038597 : Int) * 549755813888 = (827881038597 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G027082F03AtanValue.hi = q11EdgeS003G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082F03_exact : edge (q11EdgeS003G027082X + frequencyEdge 3) q11EdgeS003G027082Y = q11EdgeS003G027082F03 := by
  rw [q11EdgeS003G027082F03U_exact]
  exact q11EdgeS003G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
