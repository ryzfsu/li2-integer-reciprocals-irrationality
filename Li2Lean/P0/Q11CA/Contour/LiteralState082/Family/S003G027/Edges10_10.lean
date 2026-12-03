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
def q11EdgeS003G027082F01U : Rat := ((493196699834016229 : Rat) / 128627722502605000)
def q11EdgeS003G027082F01LogArgument : Rat := ((245621002174153563868539212235380441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082F01AtanArgument : Rat := ((25957721043895591 : Rat) / 2566574750000000)
theorem q11EdgeS003G027082F01U_exact : q11EdgeS003G027082X + frequencyEdge 1 = q11EdgeS003G027082F01U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 2 + (3 : Int) * 128627722502605000) * (128627722502605000 : Int) = (493196699834016229 : Int) * 128627722502605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G027082X + frequencyEdge 1) = N3.frac (493196699834016229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082F01U = N3.frac (493196699834016229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (493196699834016229 : Int) * 128627722502605000 = (493196699834016229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X + frequencyEdge 1) = q11EdgeS003G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082F01LogArgument_exact : q11EdgeS003G027082F01U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082F01LogArgument := by
  have hBridge1 : q11EdgeS003G027082F01U = N3.frac (493196699834016229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493196699834016229 : Int) * (493196699834016229 : Int) * (16545090996207156684231786025000000 : Int) = (243242984727164703806039212235380441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082F01U * q11EdgeS003G027082F01U) = N3.frac (243242984727164703806039212235380441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01U ^ 2) = (q11EdgeS003G027082F01U * q11EdgeS003G027082F01U) := pow_two q11EdgeS003G027082F01U
  have hBridge8 : (q11EdgeS003G027082F01U ^ 2) = N3.frac (243242984727164703806039212235380441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((243242984727164703806039212235380441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082F01U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082F01LogArgument = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 = (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082F01U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082F01AtanArgument_exact : q11EdgeS003G027082F01U / q11EdgeS003G027082Y = q11EdgeS003G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G027082F01U = N3.frac (493196699834016229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (493196699834016229 : Int) * 25725544500521 * (2566574750000000 : Int) = (25957721043895591 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082F01U / q11EdgeS003G027082Y) = N3.frac (25957721043895591) (2566574750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082F01AtanArgument = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hInt10 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25957721043895591 : Int) * 2566574750000000 = (25957721043895591 : Int) * 2566574750000000 := rfl
  have hBridge13 : (q11EdgeS003G027082F01U / q11EdgeS003G027082Y) = q11EdgeS003G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082F01LogK : Int := 4
def q11EdgeS003G027082F01LogDown : Rat := ((127522317259 : Rat) / 137438953472)
def q11EdgeS003G027082F01LogUp : Rat := ((1020178538073 : Rat) / 1099511627776)
def q11EdgeS003G027082F01LogY : Rat := ((-9916636213 : Rat) / 264961270731)
theorem q11EdgeS003G027082F01LogK_exact : logRed q11EdgeS003G027082F01LogArgument = q11EdgeS003G027082F01LogK := by
  have hBridge1 : q11EdgeS003G027082F01LogArgument = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (212831431455166601365755339589161 : Int) * 245621002174153563868539212235380441 + (-3159599998583359785127777883105579 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082F01LogArgument.num = (245621002174153563868539212235380441 : Int) ∧ q11EdgeS003G027082F01LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (212831431455166601365755339589161) (-3159599998583359785127777883105579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 245621002174153563868539212235380441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (245621002174153563868539212235380441 : Nat) < 2 ^ (117 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 245621002174153563868539212235380441 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264721455939314506947708576400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245621002174153563868539212235380441 : Int) * 1 * (264721455939314506947708576400000000 : Int) = (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082F01LogArgument / pow2z (4 : Int)) = N3.frac (245621002174153563868539212235380441) (264721455939314506947708576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (264721455939314506947708576400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264721455939314506947708576399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (245621002174153563868539212235380441 : Int) * 3 ≤ (4 : Int) * 264721455939314506947708576400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322022817234797336185216668893858677 rfl
  have hBridge42 : (q11EdgeS003G027082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (264721455939314506947708576400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264721455939314506947708576399999999 rfl
  have hInt45 : (2 : Int) * 264721455939314506947708576400000000 ≤ (245621002174153563868539212235380441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207420094643831677710200483906141323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 113 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 245621002174153563868539212235380441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G027082F01LogDown_exact : rdn (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK) = q11EdgeS003G027082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogArgument = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (264721455939314506947708576400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245621002174153563868539212235380441 : Int) * 1 * (264721455939314506947708576400000000 : Int) = (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK) = N3.frac (245621002174153563868539212235380441) (264721455939314506947708576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (264721455939314506947708576400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1020178538072 : Int) * 264721455939314506947708576400000000 ≤ (245621002174153563868539212235380441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14784796354306498159563641742729216 rfl
  have hInt18 : (245621002174153563868539212235380441 : Int) * 1099511627776 < ((1020178538072 : Int)+1) * 264721455939314506947708576400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249936659585008008788144934657270783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK)) = N3.frac (1020178538072) 1099511627776 := root129_rdn_cert (1020178538072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F01LogDown = N3.frac (127522317259) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020178538072 : Int) * 137438953472 = (127522317259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK)) = q11EdgeS003G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F01LogUp_exact : rup (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK) = q11EdgeS003G027082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogArgument = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (264721455939314506947708576400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245621002174153563868539212235380441 : Int) * 1 * (264721455939314506947708576400000000 : Int) = (245621002174153563868539212235380441 : Int) * 16545090996207156684231786025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK) = N3.frac (245621002174153563868539212235380441) (264721455939314506947708576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (264721455939314506947708576400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1020178538073 : Int)-1) * 264721455939314506947708576400000000 < (245621002174153563868539212235380441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14784796354306498159563641742729215 rfl
  have hInt18 : (245621002174153563868539212235380441 : Int) * 1099511627776 ≤ (1020178538073 : Int) * 264721455939314506947708576400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249936659585008008788144934657270784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK)) = N3.frac (1020178538073) 1099511627776 := root129_rup_cert (1020178538073 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F01LogUp = N3.frac (1020178538073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020178538073 : Int) * 1099511627776 = (1020178538073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082F01LogArgument / pow2z q11EdgeS003G027082F01LogK)) = q11EdgeS003G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F01LogY_exact : logCoordinate q11EdgeS003G027082F01LogDown = q11EdgeS003G027082F01LogY := by
  have hBridge1 : q11EdgeS003G027082F01LogDown = N3.frac (127522317259) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((127522317259 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-9916636213 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082F01LogDown - (1 : Rat)) = N3.frac (-9916636213) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((127522317259 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (264961270731 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082F01LogDown + (1 : Rat)) = N3.frac (264961270731) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9916636213 : Int) * 137438953472 * (264961270731 : Int) = (-9916636213 : Int) * 137438953472 * (264961270731 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082F01LogDown - (1 : Rat)) / (q11EdgeS003G027082F01LogDown + (1 : Rat))) = N3.frac (-9916636213) (264961270731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082F01LogDown = ((q11EdgeS003G027082F01LogDown - (1 : Rat)) / (q11EdgeS003G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082F01LogDown = N3.frac (-9916636213) (264961270731) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt23 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9916636213 : Int) * 264961270731 = (-9916636213 : Int) * 264961270731 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082F01LogDown = q11EdgeS003G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082F01LogH0 : Rat := ((19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084 : Rat) / 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345)
def q11EdgeS003G027082F01LogH1 : Rat := ((94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731 : Rat) / 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145)
def q11EdgeS003G027082F01LogH2 : Rat := ((808176019412302831733968015977642966433683296639798828454662069581664 : Rat) / 4036836661293096188470412032169902748422823707559477975412081015591945)
def q11EdgeS003G027082F01LogH3 : Rat := ((1644681383598363578170327901979071852758435495 : Rat) / 11500226052593939352208990507881704114291902749)
def q11EdgeS003G027082F01LogH4 : Rat := ((2603145730388141066836 : Rat) / 23401491662462092424787)
def q11EdgeS003G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F01LogP1 : Rat := ((98339673780982981369 : Rat) / 70204474987386277274361)
def q11EdgeS003G027082F01LogP2 : Rat := ((9670691439350151622719521862011801114161 : Rat) / 4928668308254545436660995931949301763267958321)
def q11EdgeS003G027082F01LogP3 : Rat := ((951012641382238675282004408860277103179779067751933705066409 : Rat) / 346014570967979673297463888471705949864813460647955255035321229907881)
def q11EdgeS003G027082F01LogP4 : Rat := ((93522272915120307321493882097154843081988385131800692001553733841859440954733921 : Rat) / 24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041)
def q11EdgeS003G027082F01LogP5 : Rat := ((9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849 : Rat) / 1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801)
def q11EdgeS003G027082F01LogP6 : Rat := ((904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281 : Rat) / 119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161)
theorem q11EdgeS003G027082F01LogH6_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 6 0 = q11EdgeS003G027082F01LogH6 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082F01LogH5_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 5 1 = q11EdgeS003G027082F01LogH5 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 70204474987386277274361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH6)) = q11EdgeS003G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 5 0 q11EdgeS003G027082F01LogH6 q11EdgeS003G027082F01LogH5 q11EdgeS003G027082F01LogH6_exact hBridge32
theorem q11EdgeS003G027082F01LogH4_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 4 2 = q11EdgeS003G027082F01LogH4 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH4 = N3.frac (2603145730388141066836) (23401491662462092424787) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (1 : Int) * (70204474987386277274361 : Int) = (8939970343725725579 : Int) * 70204474987386277274361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH5) = N3.frac (8939970343725725579) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23401491662462092424787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70204474987386277274361 + (8939970343725725579 : Int) * 9) * (23401491662462092424787 : Int) = (2603145730388141066836 : Int) * 9 * 70204474987386277274361 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH5)) = N3.frac (2603145730388141066836) (23401491662462092424787) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23401491662462092424787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23401491662462092424787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2603145730388141066836 : Int) * 23401491662462092424787 = (2603145730388141066836 : Int) * 23401491662462092424787 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH5)) = q11EdgeS003G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 4 1 q11EdgeS003G027082F01LogH5 q11EdgeS003G027082F01LogH4 q11EdgeS003G027082F01LogH5_exact hBridge32
theorem q11EdgeS003G027082F01LogH3_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 3 3 = q11EdgeS003G027082F01LogH3 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH3 = N3.frac (1644681383598363578170327901979071852758435495) (11500226052593939352208990507881704114291902749) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH4 = N3.frac (2603145730388141066836) (23401491662462092424787) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23401491662462092424787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1642889436084848478886998643983100587755986107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (2603145730388141066836 : Int) * (1642889436084848478886998643983100587755986107 : Int) = (255992501930728469047036856567323571778484 : Int) * 70204474987386277274361 * 23401491662462092424787 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH4) = N3.frac (255992501930728469047036856567323571778484) (1642889436084848478886998643983100587755986107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1642889436084848478886998643983100587755986107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11500226052593939352208990507881704114291902749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1642889436084848478886998643983100587755986107 + (255992501930728469047036856567323571778484 : Int) * 7) * (11500226052593939352208990507881704114291902749 : Int) = (1644681383598363578170327901979071852758435495 : Int) * 7 * 1642889436084848478886998643983100587755986107 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH4)) = N3.frac (1644681383598363578170327901979071852758435495) (11500226052593939352208990507881704114291902749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11500226052593939352208990507881704114291902749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11500226052593939352208990507881704114291902749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1644681383598363578170327901979071852758435495 : Int) * 11500226052593939352208990507881704114291902749 = (1644681383598363578170327901979071852758435495 : Int) * 11500226052593939352208990507881704114291902749 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH4)) = q11EdgeS003G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 3 2 q11EdgeS003G027082F01LogH4 q11EdgeS003G027082F01LogH3 q11EdgeS003G027082F01LogH4_exact hBridge32
theorem q11EdgeS003G027082F01LogH2_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 2 4 = q11EdgeS003G027082F01LogH2 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH2 = N3.frac (808176019412302831733968015977642966433683296639798828454662069581664) (4036836661293096188470412032169902748422823707559477975412081015591945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH3 = N3.frac (1644681383598363578170327901979071852758435495) (11500226052593939352208990507881704114291902749) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11500226052593939352208990507881704114291902749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (807367332258619237694082406433980549684564741511895595082416203118389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (1644681383598363578170327901979071852758435495 : Int) * (807367332258619237694082406433980549684564741511895595082416203118389 : Int) = (161737430736718807977121908732483349823711025580646674449173292655 : Int) * 70204474987386277274361 * 11500226052593939352208990507881704114291902749 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH3) = N3.frac (161737430736718807977121908732483349823711025580646674449173292655) (807367332258619237694082406433980549684564741511895595082416203118389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (807367332258619237694082406433980549684564741511895595082416203118389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4036836661293096188470412032169902748422823707559477975412081015591945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 807367332258619237694082406433980549684564741511895595082416203118389 + (161737430736718807977121908732483349823711025580646674449173292655 : Int) * 5) * (4036836661293096188470412032169902748422823707559477975412081015591945 : Int) = (808176019412302831733968015977642966433683296639798828454662069581664 : Int) * 5 * 807367332258619237694082406433980549684564741511895595082416203118389 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH3)) = N3.frac (808176019412302831733968015977642966433683296639798828454662069581664) (4036836661293096188470412032169902748422823707559477975412081015591945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4036836661293096188470412032169902748422823707559477975412081015591945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4036836661293096188470412032169902748422823707559477975412081015591945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (808176019412302831733968015977642966433683296639798828454662069581664 : Int) * 4036836661293096188470412032169902748422823707559477975412081015591945 = (808176019412302831733968015977642966433683296639798828454662069581664 : Int) * 4036836661293096188470412032169902748422823707559477975412081015591945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH3)) = q11EdgeS003G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 2 3 q11EdgeS003G027082F01LogH3 q11EdgeS003G027082F01LogH2 q11EdgeS003G027082F01LogH3_exact hBridge32
theorem q11EdgeS003G027082F01LogH1_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 1 5 = q11EdgeS003G027082F01LogH1 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH1 = N3.frac (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731) (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH2 = N3.frac (808176019412302831733968015977642966433683296639798828454662069581664) (4036836661293096188470412032169902748422823707559477975412081015591945) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4036836661293096188470412032169902748422823707559477975412081015591945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (808176019412302831733968015977642966433683296639798828454662069581664 : Int) * (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) = (79475766106619229761243522449175669616547822751930990009701071995079458705159677336018016 : Int) * 70204474987386277274361 * 4036836661293096188470412032169902748422823707559477975412081015591945 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH2) = N3.frac (79475766106619229761243522449175669616547822751930990009701071995079458705159677336018016) (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 + (79475766106619229761243522449175669616547822751930990009701071995079458705159677336018016 : Int) * 3) * (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) = (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731 : Int) * 3 * 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH2)) = N3.frac (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731) (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731 : Int) * 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 = (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731 : Int) * 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH2)) = q11EdgeS003G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 1 4 q11EdgeS003G027082F01LogH2 q11EdgeS003G027082F01LogH1 q11EdgeS003G027082F01LogH2_exact hBridge32
theorem q11EdgeS003G027082F01LogH0_exact : hsum (q11EdgeS003G027082F01LogY ^ 2) 0 6 = q11EdgeS003G027082F01LogH0 := by
  have hBridge1 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt2 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge6 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge8 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F01LogH0 = N3.frac (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084) (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F01LogH1 = N3.frac (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731) (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145) := rfl
  have hInt19 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98339673780982981369 : Int) * (94547475238078319463701555471610750852734511075881659447647744532120562452596321096531558731 : Int) * (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) = (9297767871728188176796055343752423990803682016658338103057650002127355406968385065613748504397282945933102282739 : Int) * 70204474987386277274361 * 283403998415915100701820935847484725549353889759389185372914130380376448981673484257586622145 := rfl
  have hBridge23 : ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH1) = N3.frac (9297767871728188176796055343752423990803682016658338103057650002127355406968385065613748504397282945933102282739) (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 + (9297767871728188176796055343752423990803682016658338103057650002127355406968385065613748504397282945933102282739 : Int) * 1) * (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) = (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084 : Int) * 1 * 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH1)) = N3.frac (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084) (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084 : Int) * 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 = (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084 : Int) * 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F01LogY ^ 2) * q11EdgeS003G027082F01LogH1)) = q11EdgeS003G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 0 5 q11EdgeS003G027082F01LogH1 q11EdgeS003G027082F01LogH0 q11EdgeS003G027082F01LogH1_exact hBridge32
theorem q11EdgeS003G027082F01LogP0_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F01LogP0 := by
  have hBridge1 : q11EdgeS003G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F01LogP1_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F01LogP1 := by
  have hBridge1 : q11EdgeS003G027082F01LogP1 = N3.frac (98339673780982981369) (70204474987386277274361) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98339673780982981369 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 1 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP0 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98339673780982981369 : Int) * 70204474987386277274361 = (98339673780982981369 : Int) * 70204474987386277274361 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP0 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 0 q11EdgeS003G027082F01LogP0 q11EdgeS003G027082F01LogP1 q11EdgeS003G027082F01LogP0_exact hBridge19
theorem q11EdgeS003G027082F01LogP2_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F01LogP2 := by
  have hBridge1 : q11EdgeS003G027082F01LogP2 = N3.frac (9670691439350151622719521862011801114161) (4928668308254545436660995931949301763267958321) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP1 = N3.frac (98339673780982981369) (70204474987386277274361) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4928668308254545436660995931949301763267958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98339673780982981369 : Int) * (98339673780982981369 : Int) * (4928668308254545436660995931949301763267958321 : Int) = (9670691439350151622719521862011801114161 : Int) * 70204474987386277274361 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP1 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (9670691439350151622719521862011801114161) (4928668308254545436660995931949301763267958321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4928668308254545436660995931949301763267958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4928668308254545436660995931949301763267958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9670691439350151622719521862011801114161 : Int) * 4928668308254545436660995931949301763267958321 = (9670691439350151622719521862011801114161 : Int) * 4928668308254545436660995931949301763267958321 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP1 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 1 q11EdgeS003G027082F01LogP1 q11EdgeS003G027082F01LogP2 q11EdgeS003G027082F01LogP1_exact hBridge19
theorem q11EdgeS003G027082F01LogP3_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F01LogP3 := by
  have hBridge1 : q11EdgeS003G027082F01LogP3 = N3.frac (951012641382238675282004408860277103179779067751933705066409) (346014570967979673297463888471705949864813460647955255035321229907881) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP2 = N3.frac (9670691439350151622719521862011801114161) (4928668308254545436660995931949301763267958321) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (4928668308254545436660995931949301763267958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346014570967979673297463888471705949864813460647955255035321229907881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9670691439350151622719521862011801114161 : Int) * (98339673780982981369 : Int) * (346014570967979673297463888471705949864813460647955255035321229907881 : Int) = (951012641382238675282004408860277103179779067751933705066409 : Int) * 4928668308254545436660995931949301763267958321 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP2 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (951012641382238675282004408860277103179779067751933705066409) (346014570967979673297463888471705949864813460647955255035321229907881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (346014570967979673297463888471705949864813460647955255035321229907881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (346014570967979673297463888471705949864813460647955255035321229907881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (951012641382238675282004408860277103179779067751933705066409 : Int) * 346014570967979673297463888471705949864813460647955255035321229907881 = (951012641382238675282004408860277103179779067751933705066409 : Int) * 346014570967979673297463888471705949864813460647955255035321229907881 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP2 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 2 q11EdgeS003G027082F01LogP2 q11EdgeS003G027082F01LogP3 q11EdgeS003G027082F01LogP2_exact hBridge19
theorem q11EdgeS003G027082F01LogP4_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F01LogP4 := by
  have hBridge1 : q11EdgeS003G027082F01LogP4 = N3.frac (93522272915120307321493882097154843081988385131800692001553733841859440954733921) (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP3 = N3.frac (951012641382238675282004408860277103179779067751933705066409) (346014570967979673297463888471705949864813460647955255035321229907881) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (346014570967979673297463888471705949864813460647955255035321229907881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951012641382238675282004408860277103179779067751933705066409 : Int) * (98339673780982981369 : Int) * (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 : Int) = (93522272915120307321493882097154843081988385131800692001553733841859440954733921 : Int) * 346014570967979673297463888471705949864813460647955255035321229907881 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP3 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (93522272915120307321493882097154843081988385131800692001553733841859440954733921) (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93522272915120307321493882097154843081988385131800692001553733841859440954733921 : Int) * 24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 = (93522272915120307321493882097154843081988385131800692001553733841859440954733921 : Int) * 24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP3 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 3 q11EdgeS003G027082F01LogP3 q11EdgeS003G027082F01LogP4 q11EdgeS003G027082F01LogP3_exact hBridge19
theorem q11EdgeS003G027082F01LogP5_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F01LogP5 := by
  have hBridge1 : q11EdgeS003G027082F01LogP5 = N3.frac (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849) (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP4 = N3.frac (93522272915120307321493882097154843081988385131800692001553733841859440954733921) (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93522272915120307321493882097154843081988385131800692001553733841859440954733921 : Int) * (98339673780982981369 : Int) * (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 : Int) = (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849 : Int) * 24291771292792722917298937358355833618516047693661930174821211175460838484143441507793139041 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP4 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849) (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849 : Int) * 1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 = (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849 : Int) * 1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP4 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 4 q11EdgeS003G027082F01LogP4 q11EdgeS003G027082F01LogP5 q11EdgeS003G027082F01LogP4_exact hBridge19
theorem q11EdgeS003G027082F01LogP6_exact : (q11EdgeS003G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F01LogP6 := by
  have hBridge1 : q11EdgeS003G027082F01LogP6 = N3.frac (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281) (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161) := rfl
  have hBridge2 : q11EdgeS003G027082F01LogP5 = N3.frac (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849) (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801) := rfl
  have hBridge3 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hInt4 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge8 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge10 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge9.trans hBridge8
  have hInt11 : (1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9196949809728991303311150528190572314178813446267995477470006128808238171520638160615550396695317849 : Int) * (98339673780982981369 : Int) * (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 : Int) = (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281 : Int) * 1705391050124174728627515675668601710655670939286312406157022267847605541241441041071711578877482233355973777427801 * 70204474987386277274361 := rfl
  have hBridge15 : (q11EdgeS003G027082F01LogP5 * (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281) (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281 : Int) * 119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 = (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281 : Int) * 119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 := rfl
  have hBridge19 : (q11EdgeS003G027082F01LogP5 * (q11EdgeS003G027082F01LogY ^ 2)) = q11EdgeS003G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01LogY ^ 2) 5 q11EdgeS003G027082F01LogP5 q11EdgeS003G027082F01LogP6 q11EdgeS003G027082F01LogP5_exact hBridge19
def q11EdgeS003G027082F01LogPositive : QI := ⟨((370769101213 : Rat) / 137438953472), ((1483076404853 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082F01LogPositive_exact : logPos q11EdgeS003G027082F01LogArgument q11EdgeS003G027082F01LogK = q11EdgeS003G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082F01LogArgument q11EdgeS003G027082F01LogK q11EdgeS003G027082F01LogDown q11EdgeS003G027082F01LogUp q11EdgeS003G027082F01LogY q11EdgeS003G027082F01LogH0 q11EdgeS003G027082F01LogP6 q11EdgeS003G027082F01LogPositive
    q11EdgeS003G027082F01LogDown_exact q11EdgeS003G027082F01LogUp_exact q11EdgeS003G027082F01LogY_exact q11EdgeS003G027082F01LogH0_exact q11EdgeS003G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01LogDown = N3.frac (127522317259) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G027082F01LogUp = N3.frac (1020178538073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F01LogY = N3.frac (-9916636213) (264961270731) := rfl
  have hBridge7 : q11EdgeS003G027082F01LogH0 = N3.frac (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084) (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345) := rfl
  have hBridge8 : q11EdgeS003G027082F01LogP6 = N3.frac (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281) (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (127522317259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127522317258 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (264961270731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264961270730 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9916636213 : Int) * 1 < (0 : Int) * 264961270731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9916636212 rfl
  have hBridge16 : q11EdgeS003G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082F01LogY) = N3.frac (9916636213) (264961270731) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9916636213) (264961270731))
  have hInt18 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9916636213 : Int) * (19905526685987100022164478938144105714973631307023636409934984108224192003223780530902248835408356672098960505607084 : Int) * (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) = (-197395866773097555730649374480275625745607768559341114069706576383195533541833954755509606364347586417356718469559998743732892 : Int) * 264961270731 * 19896228918115371833987682882800353290982827625006978071831926458222064647816812145836635086903959389153027403324345 := rfl
  have hBridge22 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0) = N3.frac (-197395866773097555730649374480275625745607768559341114069706576383195533541833954755509606364347586417356718469559998743732892) (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-197395866773097555730649374480275625745607768559341114069706576383195533541833954755509606364347586417356718469559998743732892 : Int) * (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) = (-394791733546195111461298748960551251491215537118682228139413152766391067083667909511019212728695172834713436939119997487465784 : Int) * 1 * 5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) = N3.frac (-394791733546195111461298748960551251491215537118682228139413152766391067083667909511019212728695172834713436939119997487465784) (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31722775176683785917151973943046283482021157601751670464385492677662731217069548462049173355135929973795158139942201163694422113942773822894724797691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9916636213 : Int) * (904425044068822505290667270169053464027010024759757221861123864576932077244817555548671883717042662935703355835100155281 : Int) * (31722775176683785917151973943046283482021157601751670464385492677662731217069548462049173355135929973795158139942201163694422113942773822894724797691 : Int) = (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 264961270731 * 119726083322155041786509546837195506890615530581928889490133688068354311704131500450345239234147541992206275821516909011515387235745910161 := rfl
  have hBridge32 : ((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) = N3.frac (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853) (31722775176683785917151973943046283482021157601751670464385492677662731217069548462049173355135929973795158139942201163694422113942773822894724797691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (264961270731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9916636213 : Int) * (-9916636213 : Int) * (70204474987386277274361 : Int) = (98339673780982981369 : Int) * 264961270731 * 264961270731 := rfl
  have hBridge37 : (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) = N3.frac (98339673780982981369) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082F01LogY ^ 2) = (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogY) := pow_two q11EdgeS003G027082F01LogY
  have hBridge39 : (q11EdgeS003G027082F01LogY ^ 2) = N3.frac (98339673780982981369) (70204474987386277274361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 70204474987386277274361 - (98339673780982981369 : Int) * 1) * (70204474987386277274361 : Int) = (70106135313605294292992 : Int) * 1 * 70204474987386277274361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2)) = N3.frac (70106135313605294292992) (70204474987386277274361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (31722775176683785917151973943046283482021157601751670464385492677662731217069548462049173355135929973795158139942201163694422113942773822894724797691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70204474987386277274361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (31678339157998893652307000971448752454033590633864624054856694080516325147363178393080043136959150245541057267103750396137426781564849952647389642752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (70106135313605294292992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 70204474987386277274361 * (31678339157998893652307000971448752454033590633864624054856694080516325147363178393080043136959150245541057267103750396137426781564849952647389642752 : Int) = (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 31722775176683785917151973943046283482021157601751670464385492677662731217069548462049173355135929973795158139942201163694422113942773822894724797691 * (70106135313605294292992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))) = N3.frac (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853) (31678339157998893652307000971448752454033590633864624054856694080516325147363178393080043136959150245541057267103750396137426781564849952647389642752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31678339157998893652307000971448752454033590633864624054856694080516325147363178393080043136959150245541057267103750396137426781564849952647389642752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * (15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 : Int) = (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 1 * 31678339157998893652307000971448752454033590633864624054856694080516325147363178393080043136959150245541057267103750396137426781564849952647389642752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2)))) = N3.frac (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853) (15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G027082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1020178538073 : Int) * 137438953472 - (127522317259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1020178538072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (127522317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1020178538072 : Int) = (1 : Int) * 1099511627776 * (127522317259 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) / q11EdgeS003G027082F01LogDown) = N3.frac (1) (1020178538072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-394791733546195111461298748960551251491215537118682228139413152766391067083667909511019212728695172834713436939119997487465784 : Int) * 15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 - (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195) * (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) = (-41515984039023541819371181252959730605723760641370557246260374270125598838203767721611658361701826454846882992394626380626432553480449187114179158447 : Int) * 5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 * 15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) = N3.frac (-41515984039023541819371181252959730605723760641370557246260374270125598838203767721611658361701826454846882992394626380626432553480449187114179158447) (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41515984039023541819371181252959730605723760641370557246260374270125598838203767721611658361701826454846882992394626380626432553480449187114179158447 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) * (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Int) = (142624532605569992844653009123626533517341808011297244809530661334443393130058008166467427630769113513539354784243572898410053371794864206214781177618824403931530113 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogK : Rat) * L2.lo)) = N3.frac (142624532605569992844653009123626533517341808011297244809530661334443393130058008166467427630769113513539354784243572898410053371794864206214781177618824403931530113) (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-394791733546195111461298748960551251491215537118682228139413152766391067083667909511019212728695172834713436939119997487465784 : Int) * 15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 + (8968854143957006120234815142292290213303340421646635091396296172342112561647271037932098686123350316534148789099979056341487790853 : Int) * 5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195) * (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) = (-41515984039023541191551391175969302189286700680910242315026544754861142440463035657663779046392853799599974963760104223236017316481915243210033798737 : Int) * 5271730096898718266797942431629038951754547811421379662654839431426258432067974531066389723759213696305204678600483704948246195 * 15839169578999446826153500485724376227016795316932312027428347040258162573681589196540021568479575122770528633551875198068713390782424976323694821376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) = N3.frac (-41515984039023541191551391175969302189286700680910242315026544754861142440463035657663779046392853799599974963760104223236017316481915243210033798737) (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1020178538072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41515984039023541191551391175969302189286700680910242315026544754861142440463035657663779046392853799599974963760104223236017316481915243210033798737 : Int) * 1020178538072 + (1 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) * (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) = (-41515984038480135390922937432444143020072202161669540602962787932629893291004467307230750528155467882759903835656757100135810870981108104488079269457 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 * 1020178538072 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) / q11EdgeS003G027082F01LogDown)) = N3.frac (-41515984038480135390922937432444143020072202161669540602962787932629893291004467307230750528155467882759903835656757100135810870981108104488079269457) (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41515984038480135390922937432444143020072202161669540602962787932629893291004467307230750528155467882759903835656757100135810870981108104488079269457 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160) * (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Int) = (142624532605621816120282598925565115951167591602348578171640793330776155774924881812251524405238658978970814418673982310572690671446639910632555355522909515233459327 : Int) * 554370935264980638915372517000353167945587836092630920959992146409035690078855621878900754896785129296968502174315631932404968677384874171329318748160 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) / q11EdgeS003G027082F01LogDown)) + ((q11EdgeS003G027082F01LogK : Rat) * L2.hi)) = N3.frac (142624532605621816120282598925565115951167591602348578171640793330776155774924881812251524405238658978970814418673982310572690671446639910632555355522909515233459327) (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2966152809704 : Int) * 52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 ≤ (142624532605569992844653009123626533517341808011297244809530661334443393130058008166467427630769113513539354784243572898410053371794864206214781177618824403931530113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15639548521813500608955199130081607072186971086125798342711450954082613923089041018449126158517339266122429098866003156830207967122029924934136026269608594991218688 rfl
  have hInt115 : (142624532605569992844653009123626533517341808011297244809530661334443393130058008166467427630769113513539354784243572898410053371794864206214781177618824403931530113 : Int) * 1099511627776 < ((2966152809704 : Int)+1) * 52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37229383750618887593270726029406419350846536842019698117248737569117963820332096016815914706120524779685266497286839549125771253972566381993479973730391405008781311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogK : Rat) * L2.lo))) = N3.frac (2966152809704) 1099511627776 := root129_rdn_cert (2966152809704 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2966152809706 : Int)-1) * 52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 < (142624532605621816120282598925565115951167591602348578171640793330776155774924881812251524405238658978970814418673982310572690671446639910632555355522909515233459327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19750910393555706767389486164340700044715715306906375352807580647505289275855788334105178929263196032532080863765790240091211479263354312107352753899933289259466751 rfl
  have hInt119 : (142624532605621816120282598925565115951167591602348578171640793330776155774924881812251524405238658978970814418673982310572690671446639910632555355522909515233459327 : Int) * 1099511627776 ≤ (2966152809706 : Int) * 52868932272432388202225925159488026423033507928145496459960188523200577743421137035265040864637864045807695596152842705955979221094596306927616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33118021878876681434836438995147326378317792621239121107152607875695288467565348701159861935374668013275614732387052465864767741831241994820263246100066710740533248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) / q11EdgeS003G027082F01LogDown)) + ((q11EdgeS003G027082F01LogK : Rat) * L2.hi))) = N3.frac (2966152809706) 1099511627776 := root129_rup_cert (2966152809706 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082F01LogPositive.lo = N3.frac (370769101213) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G027082F01LogPositive.hi = N3.frac (1483076404853) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2966152809704 : Int) * 137438953472 = (370769101213 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogK : Rat) * L2.lo))) = q11EdgeS003G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2966152809706 : Int) * 549755813888 = (1483076404853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082F01LogY * q11EdgeS003G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F01LogY) * q11EdgeS003G027082F01LogP6) / ((1 : Rat) - (q11EdgeS003G027082F01LogY ^ 2))))) + ((q11EdgeS003G027082F01LogUp - q11EdgeS003G027082F01LogDown) / q11EdgeS003G027082F01LogDown)) + ((q11EdgeS003G027082F01LogK : Rat) * L2.hi))) = q11EdgeS003G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082F01LogValue : QI := ⟨((370769101213 : Rat) / 137438953472), ((1483076404853 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082F01LogValue_exact : logI q11EdgeS003G027082F01LogArgument = q11EdgeS003G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082F01LogArgument q11EdgeS003G027082F01LogK q11EdgeS003G027082F01LogPositive q11EdgeS003G027082F01LogValue q11EdgeS003G027082F01LogK_exact q11EdgeS003G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01LogArgument = N3.frac (245621002174153563868539212235380441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (245621002174153563868539212235380441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245621002174153563868539212235380440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F01LogPositive.lo = N3.frac (370769101213) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G027082F01LogPositive.hi = N3.frac (1483076404853) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G027082F01LogValue.lo = N3.frac (370769101213) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G027082F01LogValue.hi = N3.frac (1483076404853) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (370769101213 : Int) * 137438953472 = (370769101213 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G027082F01LogPositive.lo = q11EdgeS003G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1483076404853 : Int) * 549755813888 = (1483076404853 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G027082F01LogPositive.hi = q11EdgeS003G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082F01AtanMagnitude : Rat := ((25957721043895591 : Rat) / 2566574750000000)
def q11EdgeS003G027082F01AtanReduced : Rat := ((2566574750000000 : Rat) / 25957721043895591)
def q11EdgeS003G027082F01AtanRatio : Rat := ((2566574750000000 : Rat) / 25957721043895591)
def q11EdgeS003G027082F01AtanDown : Rat := ((108714427449 : Rat) / 1099511627776)
def q11EdgeS003G027082F01AtanUp : Rat := ((54357213725 : Rat) / 549755813888)
def q11EdgeS003G027082F01AtanIndex : Nat := 0
theorem q11EdgeS003G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082F01AtanArgument = q11EdgeS003G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082F01AtanArgument = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2566574750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2566574749999999 rfl
  have hInt5 : (0 : Int) * 2566574750000000 ≤ (25957721043895591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25957721043895591 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082F01AtanMagnitude = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hInt8 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25957721043895591 : Int) * 2566574750000000 = (25957721043895591 : Int) * 2566574750000000 := rfl
  have hBridge11 : q11EdgeS003G027082F01AtanArgument = q11EdgeS003G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082F01AtanMagnitude = q11EdgeS003G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G027082F01AtanMagnitude = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2566574750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2566574749999999 rfl
  have hInt5 : (1 : Int) * 2566574750000000 < (25957721043895591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23391146293895590 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2566574750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2566574750000000 * (25957721043895591 : Int) = (2566574750000000 : Int) * 1 * (25957721043895591 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082F01AtanMagnitude) = N3.frac (2566574750000000) (25957721043895591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082F01AtanReduced = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hInt14 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2566574750000000 : Int) * 25957721043895591 = (2566574750000000 : Int) * 25957721043895591 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082F01AtanMagnitude) = q11EdgeS003G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082F01AtanIndex_exact : atIdx q11EdgeS003G027082F01AtanReduced = q11EdgeS003G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G027082F01AtanReduced = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25957721043895591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25957721043895590 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2566574750000000 : Int) * 8 < (1 : Int) * 25957721043895591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5425123043895590 rfl
  have hBridge13 : q11EdgeS003G027082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G027082F01AtanIndex]
theorem q11EdgeS003G027082F01AtanRatio_exact : (q11EdgeS003G027082F01AtanReduced - (q11EdgeS003G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082F01AtanReduced * ((q11EdgeS003G027082F01AtanIndex : Rat) / 4)) = q11EdgeS003G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G027082F01AtanReduced = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G027082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G027082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G027082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2566574750000000 : Int) * 1 - (0 : Int) * 25957721043895591) * (25957721043895591 : Int) = (2566574750000000 : Int) * 25957721043895591 * 1 := rfl
  have hBridge16 : (q11EdgeS003G027082F01AtanReduced - ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2566574750000000) (25957721043895591) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2566574750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25957721043895591 * 1 := rfl
  have hBridge22 : (q11EdgeS003G027082F01AtanReduced * ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082F01AtanReduced * ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2566574750000000 : Int) * 1 * (25957721043895591 : Int) = (2566574750000000 : Int) * 25957721043895591 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F01AtanReduced - ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F01AtanReduced * ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2566574750000000) (25957721043895591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082F01AtanRatio = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hInt35 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25957721043895591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2566574750000000 : Int) * 25957721043895591 = (2566574750000000 : Int) * 25957721043895591 := rfl
  have hBridge38 : ((q11EdgeS003G027082F01AtanReduced - ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F01AtanReduced * ((q11EdgeS003G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082F01AtanDown_exact : rdn q11EdgeS003G027082F01AtanRatio = q11EdgeS003G027082F01AtanDown := by
  have hBridge1 : q11EdgeS003G027082F01AtanRatio = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hInt2 : 0 < (25957721043895591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108714427449 : Int) * 25957721043895591 ≤ (2566574750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13312483899522641 rfl
  have hInt4 : (2566574750000000 : Int) * 1099511627776 < ((108714427449 : Int)+1) * 25957721043895591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12645237144372949 rfl
  have hBridge5 : (rdn q11EdgeS003G027082F01AtanRatio) = N3.frac (108714427449) 1099511627776 := root129_rdn_cert (108714427449 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108714427449 : Int) * 1099511627776 = (108714427449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082F01AtanRatio) = q11EdgeS003G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082F01AtanUp_exact : rup q11EdgeS003G027082F01AtanRatio = q11EdgeS003G027082F01AtanUp := by
  have hBridge1 : q11EdgeS003G027082F01AtanRatio = N3.frac (2566574750000000) (25957721043895591) := rfl
  have hInt2 : 0 < (25957721043895591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108714427450 : Int)-1) * 25957721043895591 < (2566574750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13312483899522640 rfl
  have hInt4 : (2566574750000000 : Int) * 1099511627776 ≤ (108714427450 : Int) * 25957721043895591 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12645237144372950 rfl
  have hBridge5 : (rup q11EdgeS003G027082F01AtanRatio) = N3.frac (108714427450) 1099511627776 := root129_rup_cert (108714427450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F01AtanUp = N3.frac (54357213725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108714427450 : Int) * 549755813888 = (54357213725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082F01AtanRatio) = q11EdgeS003G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082F01AtanH0 : Rat := ((990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G027082F01AtanH1 : Rat := ((817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G027082F01AtanH2 : Rat := ((135104362116560476363282529504286017837846992457289143327620127300707029677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G027082F01AtanH3 : Rat := ((15955253300024495243757933452651400873079740264615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G027082F01AtanH4 : Rat := ((13191814575140845959939527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F01AtanP1 : Rat := ((11818826735563884647601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082F01AtanP2 : Rat := ((139684665405279670122363470721270103955055201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082F01AtanP3 : Rat := ((1650908858040215013721489831779735292017134321843431673358387222801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082F01AtanP4 : Rat := ((19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082F01AtanP5 : Rat := ((230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082F01AtanP6 : Rat := ((2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082F01AtanH6_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 6 0 = q11EdgeS003G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082F01AtanH5_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 5 1 = q11EdgeS003G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11818826735563884647601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH6)) = q11EdgeS003G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 5 0 q11EdgeS003G027082F01AtanH6 q11EdgeS003G027082F01AtanH5 q11EdgeS003G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46dd8614e71d0c8f : q11EdgeS003G027082F01AtanH4 = N3.frac (13191814575140845959939527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanH4_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 4 2 = q11EdgeS003G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH4 = N3.frac (13191814575140845959939527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46dd8614e71d0c8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11818826735563884647601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11818826735563884647601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH5) = N3.frac (-11818826735563884647601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11818826735563884647601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13191814575140845959939527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH5)) = N3.frac (13191814575140845959939527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13191814575140845959939527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13191814575140845959939527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH5)) = q11EdgeS003G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 4 1 q11EdgeS003G027082F01AtanH5 q11EdgeS003G027082F01AtanH4 q11EdgeS003G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05a016248f757de2 : q11EdgeS003G027082F01AtanH3 = N3.frac (15955253300024495243757933452651400873079740264615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanH3_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 3 3 = q11EdgeS003G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH3 = N3.frac (15955253300024495243757933452651400873079740264615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_05a016248f757de2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH4 = N3.frac (13191814575140845959939527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46dd8614e71d0c8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11818826735563884647601 : Int) * (13191814575140845959939527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17323530087919550926085672461101763305073958303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH4) = N3.frac (-17323530087919550926085672461101763305073958303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17323530087919550926085672461101763305073958303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15955253300024495243757933452651400873079740264615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH4)) = N3.frac (15955253300024495243757933452651400873079740264615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15955253300024495243757933452651400873079740264615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15955253300024495243757933452651400873079740264615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH4)) = q11EdgeS003G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 3 2 q11EdgeS003G027082F01AtanH4 q11EdgeS003G027082F01AtanH3 q11EdgeS003G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_843b94461a5dcbe4 : q11EdgeS003G027082F01AtanH2 = N3.frac (135104362116560476363282529504286017837846992457289143327620127300707029677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanH2_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 2 4 = q11EdgeS003G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH2 = N3.frac (135104362116560476363282529504286017837846992457289143327620127300707029677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_843b94461a5dcbe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH3 = N3.frac (15955253300024495243757933452651400873079740264615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_05a016248f757de2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11818826735563884647601 : Int) * (15955253300024495243757933452651400873079740264615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-188572374275023402926275610583741576173853520426703289548710039764938615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH3) = N3.frac (-188572374275023402926275610583741576173853520426703289548710039764938615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-188572374275023402926275610583741576173853520426703289548710039764938615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135104362116560476363282529504286017837846992457289143327620127300707029677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH3)) = N3.frac (135104362116560476363282529504286017837846992457289143327620127300707029677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135104362116560476363282529504286017837846992457289143327620127300707029677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135104362116560476363282529504286017837846992457289143327620127300707029677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH3)) = q11EdgeS003G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 2 3 q11EdgeS003G027082F01AtanH3 q11EdgeS003G027082F01AtanH2 q11EdgeS003G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9018a43d144091d : q11EdgeS003G027082F01AtanH1 = N3.frac (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanH1_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 1 5 = q11EdgeS003G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH1 = N3.frac (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9018a43d144091d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH2 = N3.frac (135104362116560476363282529504286017837846992457289143327620127300707029677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_843b94461a5dcbe4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11818826735563884647601 : Int) * (135104362116560476363282529504286017837846992457289143327620127300707029677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1596775047074509419908153730763996143913757135681158224088059818094757882721919957382558593854877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH2) = N3.frac (-1596775047074509419908153730763996143913757135681158224088059818094757882721919957382558593854877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1596775047074509419908153730763996143913757135681158224088059818094757882721919957382558593854877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH2)) = N3.frac (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH2)) = q11EdgeS003G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 1 4 q11EdgeS003G027082F01AtanH2 q11EdgeS003G027082F01AtanH1 q11EdgeS003G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d5d94eafe505341 : q11EdgeS003G027082F01AtanH0 = N3.frac (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanH0_exact : hsum (-q11EdgeS003G027082F01AtanDown ^ 2) 0 6 = q11EdgeS003G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge8 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (-11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F01AtanH0 = N3.frac (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d5d94eafe505341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F01AtanH1 = N3.frac (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9018a43d144091d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11818826735563884647601 : Int) * (817564683688326853462358895682985575690299969700267841757346839557270320777380851886692727689017129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3220885113876142665557323284381691139732757067874302138516965573190625462000739085748189610259641104944144897968072585843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH1) = N3.frac (-3220885113876142665557323284381691139732757067874302138516965573190625462000739085748189610259641104944144897968072585843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3220885113876142665557323284381691139732757067874302138516965573190625462000739085748189610259641104944144897968072585843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH1)) = N3.frac (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F01AtanDown ^ 2)) * q11EdgeS003G027082F01AtanH1)) = q11EdgeS003G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F01AtanDown ^ 2) 0 5 q11EdgeS003G027082F01AtanH1 q11EdgeS003G027082F01AtanH0 q11EdgeS003G027082F01AtanH1_exact hBridge33
theorem q11EdgeS003G027082F01AtanP0_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dafd49bbd38f40e5 : q11EdgeS003G027082F01AtanP1 = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP1_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP1 = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dafd49bbd38f40e5
  have hBridge2 : q11EdgeS003G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP0 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11818826735563884647601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11818826735563884647601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP0 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 0 q11EdgeS003G027082F01AtanP0 q11EdgeS003G027082F01AtanP1 q11EdgeS003G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e577f9e6f855827 : q11EdgeS003G027082F01AtanP2 = N3.frac (139684665405279670122363470721270103955055201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP2_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP2 = N3.frac (139684665405279670122363470721270103955055201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e577f9e6f855827
  have hBridge2 : q11EdgeS003G027082F01AtanP1 = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dafd49bbd38f40e5
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11818826735563884647601 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (139684665405279670122363470721270103955055201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP1 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (139684665405279670122363470721270103955055201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139684665405279670122363470721270103955055201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (139684665405279670122363470721270103955055201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP1 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 1 q11EdgeS003G027082F01AtanP1 q11EdgeS003G027082F01AtanP2 q11EdgeS003G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_136891dde6ac563c : q11EdgeS003G027082F01AtanP3 = N3.frac (1650908858040215013721489831779735292017134321843431673358387222801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP3_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP3 = N3.frac (1650908858040215013721489831779735292017134321843431673358387222801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_136891dde6ac563c
  have hBridge2 : q11EdgeS003G027082F01AtanP2 = N3.frac (139684665405279670122363470721270103955055201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e577f9e6f855827
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139684665405279670122363470721270103955055201 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1650908858040215013721489831779735292017134321843431673358387222801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP2 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (1650908858040215013721489831779735292017134321843431673358387222801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1650908858040215013721489831779735292017134321843431673358387222801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1650908858040215013721489831779735292017134321843431673358387222801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP2 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 2 q11EdgeS003G027082F01AtanP2 q11EdgeS003G027082F01AtanP3 q11EdgeS003G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a20b4405fb37dab6 : q11EdgeS003G027082F01AtanP4 = N3.frac (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP4_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP4 = N3.frac (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a20b4405fb37dab6
  have hBridge2 : q11EdgeS003G027082F01AtanP3 = N3.frac (1650908858040215013721489831779735292017134321843431673358387222801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_136891dde6ac563c
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1650908858040215013721489831779735292017134321843431673358387222801 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP3 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP3 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 3 q11EdgeS003G027082F01AtanP3 q11EdgeS003G027082F01AtanP4 q11EdgeS003G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b56b216694ac0927 : q11EdgeS003G027082F01AtanP5 = N3.frac (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP5_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP5 = N3.frac (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b56b216694ac0927
  have hBridge2 : q11EdgeS003G027082F01AtanP4 = N3.frac (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a20b4405fb37dab6
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19511805749384935068957311846367599773868960006881389360760459731151076304041842957150401 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP4 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP4 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 4 q11EdgeS003G027082F01AtanP4 q11EdgeS003G027082F01AtanP5 q11EdgeS003G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44670d1921365a49 : q11EdgeS003G027082F01AtanP6 = N3.frac (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanP6_exact : (q11EdgeS003G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G027082F01AtanP6 = N3.frac (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44670d1921365a49
  have hBridge2 : q11EdgeS003G027082F01AtanP5 = N3.frac (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b56b216694ac0927
  have hBridge3 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108714427449 : Int) * (108714427449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11818826735563884647601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F01AtanDown ^ 2) = (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanDown) := pow_two q11EdgeS003G027082F01AtanDown
  have hBridge10 : (q11EdgeS003G027082F01AtanDown ^ 2) = N3.frac (11818826735563884647601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230606651449959788108282835657438861270183675566367854352732956176116935439109597964437114902622072611040838001 : Int) * (11818826735563884647601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F01AtanP5 * (q11EdgeS003G027082F01AtanDown ^ 2)) = N3.frac (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F01AtanP5 * (q11EdgeS003G027082F01AtanDown ^ 2)) = q11EdgeS003G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F01AtanDown ^ 2) 5 q11EdgeS003G027082F01AtanP5 q11EdgeS003G027082F01AtanP6 q11EdgeS003G027082F01AtanP5_exact hBridge19
def q11EdgeS003G027082F01AtanSeries : QI := ⟨((1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Rat) / (5005 * 2 ^ 520)), ((1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G027082F01AtanShifted : QI := ⟨((1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Rat) / (5005 * 2 ^ 520)), ((1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G027082F01AtanPositive : QI := ⟨((482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G027082F01AtanValue : QI := ⟨((1618746610139 : Rat) / 1099511627776), ((1618746610141 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cc89c9de98becc3a : q11EdgeS003G027082F01AtanSeries.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08a9e1aef1dfc0c5 : q11EdgeS003G027082F01AtanSeries.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanSeries_exact : atser q11EdgeS003G027082F01AtanRatio = q11EdgeS003G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082F01AtanRatio q11EdgeS003G027082F01AtanDown q11EdgeS003G027082F01AtanUp q11EdgeS003G027082F01AtanH0 q11EdgeS003G027082F01AtanP6 q11EdgeS003G027082F01AtanSeries
    q11EdgeS003G027082F01AtanDown_exact q11EdgeS003G027082F01AtanUp_exact q11EdgeS003G027082F01AtanH0_exact q11EdgeS003G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01AtanDown = N3.frac (108714427449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082F01AtanUp = N3.frac (54357213725) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082F01AtanH0 = N3.frac (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d5d94eafe505341
  have hBridge7 : q11EdgeS003G027082F01AtanP6 = N3.frac (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44670d1921365a49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108714427449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108714427449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (108714427449 : Int) * (990945317949583664351971557936777880477203973171376750301286886694958709014483120846665271402593423997878576311539712363917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (107730052874156250717947979535429339015966984839714180164074642134934171965205727531519891101485137263661866014332294081269382981957733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) = N3.frac (107730052874156250717947979535429339015966984839714180164074642134934171965205727531519891101485137263661866014332294081269382981957733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108714427449 : Int) * (2725500057555646808756415463812809412421934792585894913013950634409099521998646155649841336678770082843670905188183753613013614285601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) = N3.frac (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat)) = N3.frac (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((107730052874156250717947979535429339015966984839714180164074642134934171965205727531519891101485137263661866014332294081269382981957733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) - ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat))) = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((107730052874156250717947979535429339015966984839714180164074642134934171965205727531519891101485137263661866014332294081269382981957733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (296301178269378689270817706853979353783608749384788135621593302169335572969742396964617437444725332789859980230912960374242460192501239879861849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1693089352084330952643013181740005952111480937992357751077656683668138918621651346636688424831417132798280702494513498584793995017913526927205103711157585578969 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) + ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat))) = N3.frac (1693089352084330952643013181740005952111480937992357751077656683668138918621651346636688424831417132798280702494513498584793995017913526927205103711157585578969) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54357213725 : Int) * 1099511627776 - (108714427449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G027082F01AtanUp - q11EdgeS003G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1693089352084330952643013181740005952111480937992357751077656683668138918621651346636688424831417132798280702494513498584793995017913526927205103711157585578969 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) + ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F01AtanUp - q11EdgeS003G027082F01AtanDown)) = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082F01AtanSeries.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc89c9de98becc3a
  have hBridge52 : q11EdgeS003G027082F01AtanSeries.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a9e1aef1dfc0c5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) - ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat))) = q11EdgeS003G027082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanH0) + ((q11EdgeS003G027082F01AtanDown * q11EdgeS003G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F01AtanUp - q11EdgeS003G027082F01AtanDown)) = q11EdgeS003G027082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9015d9997ef2114a : q11EdgeS003G027082F01AtanShifted.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ab37d2a3a4d45a0 : q11EdgeS003G027082F01AtanShifted.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanShifted_exact : atanS q11EdgeS003G027082F01AtanReduced = q11EdgeS003G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082F01AtanReduced q11EdgeS003G027082F01AtanRatio q11EdgeS003G027082F01AtanIndex q11EdgeS003G027082F01AtanSeries q11EdgeS003G027082F01AtanShifted
    q11EdgeS003G027082F01AtanIndex_exact q11EdgeS003G027082F01AtanRatio_exact q11EdgeS003G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01AtanSeries.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc89c9de98becc3a
  have hBridge5 : q11EdgeS003G027082F01AtanSeries.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a9e1aef1dfc0c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G027082F01AtanSeries.lo) = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G027082F01AtanSeries.hi) = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G027082F01AtanShifted.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9015d9997ef2114a
  have hBridge17 : q11EdgeS003G027082F01AtanShifted.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab37d2a3a4d45a0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G027082F01AtanSeries.lo) = q11EdgeS003G027082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G027082F01AtanSeries.hi) = q11EdgeS003G027082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G027082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6524c79913e54315 : q11EdgeS003G027082F01AtanPositive.lo = N3.frac (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35a24f37ae8cbf8d : q11EdgeS003G027082F01AtanPositive.hi = N3.frac (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F01AtanPositive_exact : atanP q11EdgeS003G027082F01AtanMagnitude = q11EdgeS003G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082F01AtanMagnitude q11EdgeS003G027082F01AtanReduced q11EdgeS003G027082F01AtanShifted q11EdgeS003G027082F01AtanPositive
    q11EdgeS003G027082F01AtanReduced_exact q11EdgeS003G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01AtanMagnitude = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2566574750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2566574749999999 rfl
  have hInt7 : (1 : Int) * 2566574750000000 < (25957721043895591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23391146293895590 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082F01AtanShifted.lo = N3.frac (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9015d9997ef2114a
  have hBridge24 : q11EdgeS003G027082F01AtanShifted.hi = N3.frac (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab37d2a3a4d45a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1693089352099955304137344722858070846246595735352629484781694864278188999204576332189481351760119264844113479810168432375056635165505244045479941579115567909849 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F01AtanShifted.hi) = N3.frac (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1693089352084102800735745760149267422477203373889944372340630396803710291778980958245501723185754377371448263988265306400016192038425360232856877756450091955239 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F01AtanShifted.lo) = N3.frac (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082F01AtanPositive.lo = N3.frac (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6524c79913e54315
  have hBridge46 : q11EdgeS003G027082F01AtanPositive.hi = N3.frac (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35a24f37ae8cbf8d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F01AtanShifted.hi) = q11EdgeS003G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F01AtanShifted.lo) = q11EdgeS003G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082F01AtanValue_exact : atanI q11EdgeS003G027082F01AtanArgument = q11EdgeS003G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082F01AtanArgument q11EdgeS003G027082F01AtanMagnitude q11EdgeS003G027082F01AtanPositive q11EdgeS003G027082F01AtanValue
    q11EdgeS003G027082F01AtanMagnitude_exact q11EdgeS003G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01AtanArgument = N3.frac (25957721043895591) (2566574750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2566574750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2566574749999999 rfl
  have hInt7 : (0 : Int) * 2566574750000000 ≤ (25957721043895591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25957721043895591 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F01AtanPositive.lo = N3.frac (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6524c79913e54315
  have hBridge10 : q11EdgeS003G027082F01AtanPositive.hi = N3.frac (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35a24f37ae8cbf8d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1618746610139 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227730256006901175553840246785981335686320696004708222951197140910242655760030793765455280074058640632227970819775094604843757613227683506746418662164822008901416527748661248 rfl
  have hInt13 : (482404060689549642247512082022779767582179192023470503193753854181982593658918995774908879039155106885969193938962580727190431768225549529026186145889369806741814998903374923 : Int) * 1099511627776 < ((1618746610139 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99936143843502625634480041866461339450565172804202562476080325036180337260077129178360056167764365498575786261393668503178889767015444337891766949531715591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G027082F01AtanPositive.lo) = N3.frac (1618746610139) 1099511627776 := root129_rdn_cert (1618746610139 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1618746610141 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232514950094563136127540967459165575288832052747256464622386797207384090587350298362368412038727552130779957389514817962901201614417980809033632937570001087319828135344603135 rfl
  have hInt17 : (482404060689852004756047366893522330406964489325930049188934904991223350959498898385249736309522310766753204698806017466047584005609693130421078889906244701080705695028263861 : Int) * 1099511627776 ≤ (1618746610141 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95151449755840665060779321193277099848053816061654320804890668739038902432757624581446924203095454000023799691653945145121445765825147035604552674126536512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G027082F01AtanPositive.hi) = N3.frac (1618746610141) 1099511627776 := root129_rup_cert (1618746610141 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082F01AtanValue.lo = N3.frac (1618746610139) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082F01AtanValue.hi = N3.frac (1618746610141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618746610139 : Int) * 1099511627776 = (1618746610139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082F01AtanPositive.lo) = q11EdgeS003G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618746610141 : Int) * 1099511627776 = (1618746610141 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082F01AtanPositive.hi) = q11EdgeS003G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082F01 : EV := ⟨⟨((2084394610729 : Rat) / 1099511627776), ((2084394610735 : Rat) / 1099511627776)⟩, ⟨((370769101213 : Rat) / 274877906944), ((1483076404853 : Rat) / 1099511627776)⟩, ⟨((1618746610139 : Rat) / 1099511627776), ((1618746610141 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082F01AtU_exact : edge q11EdgeS003G027082F01U q11EdgeS003G027082Y = q11EdgeS003G027082F01 := by
  refine q11Edge082_exact q11EdgeS003G027082F01U q11EdgeS003G027082Y q11EdgeS003G027082F01LogArgument q11EdgeS003G027082F01AtanArgument q11EdgeS003G027082F01LogValue q11EdgeS003G027082F01AtanValue q11EdgeS003G027082F01
    q11EdgeS003G027082F01LogArgument_exact q11EdgeS003G027082F01AtanArgument_exact q11EdgeS003G027082F01LogValue_exact q11EdgeS003G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F01U = N3.frac (493196699834016229) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (493196699834016229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493196699834016229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082F01LogValue.lo = N3.frac (370769101213) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G027082F01LogValue.hi = N3.frac (1483076404853) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (370769101213 : Int) * (274877906944 : Int) = (370769101213 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) = N3.frac (370769101213) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1483076404853 : Int) * (1099511627776 : Int) = (1483076404853 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) = N3.frac (1483076404853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082F01AtanValue.lo = N3.frac (1618746610139) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082F01AtanValue.hi = N3.frac (1618746610141) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((370769101213 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (95891194269 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (95891194269) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (493196699834016229 : Int) * (95891194269 : Int) * (35356919136489711987589120000 : Int) = (47293220556613330269537791601 : Int) * 128627722502605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (47293220556613330269537791601) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1618746610139 : Int) * (1767845956824485599379456 : Int) = (986725616854827205184375 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.lo) = N3.frac (986725616854827205184375) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((47293220556613330269537791601 : Int) * 1767845956824485599379456 + (986725616854827205184375 : Int) * 35356919136489711987589120000) * (35356919136489711987589120000 : Int) = (67027732893709874373225291601 : Int) * 35356919136489711987589120000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.lo)) = N3.frac (67027732893709874373225291601) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1483076404853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (383564777077 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (383564777077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (493196699834016229 : Int) * (383564777077 : Int) * (141427676545958847950356480000 : Int) = (189172882226946517777985182633 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (189172882226946517777985182633) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1618746610141 : Int) * (1767845956824485599379456 : Int) = (986725616856046328190625 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.hi) = N3.frac (986725616856046328190625) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((189172882226946517777985182633 : Int) * 1767845956824485599379456 + (986725616856046328190625 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (268110931575430224033235182633 : Int) * 141427676545958847950356480000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.hi)) = N3.frac (268110931575430224033235182633) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35356919136489711987589120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2084394610729 : Int) * 35356919136489711987589120000 ≤ (67027732893709874373225291601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17678725705259457792102629376 rfl
  have hInt80 : (67027732893709874373225291601 : Int) * 1099511627776 < ((2084394610729 : Int)+1) * 35356919136489711987589120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17678193431230254195486490623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.lo))) = N3.frac (2084394610729) 1099511627776 := root129_rdn_cert (2084394610729 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2084394610735 : Int)-1) * 141427676545958847950356480000 < (268110931575430224033235182633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13087220024382694108019294207 rfl
  have hInt84 : (268110931575430224033235182633 : Int) * 1099511627776 ≤ (2084394610735 : Int) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128340456521576153842337185792 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.hi))) = N3.frac (2084394610735) 1099511627776 := root129_rup_cert (2084394610735 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082F01.g.lo = N3.frac (2084394610729) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2084394610729 : Int) * 1099511627776 = (2084394610729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.lo))) = q11EdgeS003G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082F01.g.hi = N3.frac (2084394610735) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2084394610735 : Int) * 1099511627776 = (2084394610735 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F01AtanValue.hi))) = q11EdgeS003G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082F01.l.lo = N3.frac (370769101213) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (370769101213 : Int) * 274877906944 = (370769101213 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.lo) = q11EdgeS003G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082F01.l.hi = N3.frac (1483076404853) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1483076404853 : Int) * 1099511627776 = (1483076404853 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F01LogValue.hi) = q11EdgeS003G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082F01.a.lo = N3.frac (1618746610139) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1618746610139 : Int) * 1099511627776 = (1618746610139 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082F01AtanValue.lo = q11EdgeS003G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082F01.a.hi = N3.frac (1618746610141) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1618746610141 : Int) * 1099511627776 = (1618746610141 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082F01AtanValue.hi = q11EdgeS003G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082F01_exact : edge (q11EdgeS003G027082X + frequencyEdge 1) q11EdgeS003G027082Y = q11EdgeS003G027082F01 := by
  rw [q11EdgeS003G027082F01U_exact]
  exact q11EdgeS003G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
