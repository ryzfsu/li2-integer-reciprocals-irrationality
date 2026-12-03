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
def q11EdgeS003G027082P08U : Rat := ((139470462951852479 : Rat) / 128627722502605000)
def q11EdgeS003G027082P08LogArgument : Rat := ((21830027482992914972473737778445441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082P08AtanArgument : Rat := ((139470462951852479 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082P08U_exact : q11EdgeS003G027082X - pinnedEdge 8 = q11EdgeS003G027082P08U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (40 : Int) * 128627722502605000) * (128627722502605000 : Int) = (139470462951852479 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 8) = N3.frac (139470462951852479) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P08U = N3.frac (139470462951852479) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139470462951852479 : Int) * 128627722502605000 = (139470462951852479 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 8) = q11EdgeS003G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P08LogArgument_exact : q11EdgeS003G027082P08U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P08LogArgument := by
  have hBridge1 : q11EdgeS003G027082P08U = N3.frac (139470462951852479) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139470462951852479 : Int) * (139470462951852479 : Int) * (16545090996207156684231786025000000 : Int) = (19452010036004054909973737778445441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082P08U * q11EdgeS003G027082P08U) = N3.frac (19452010036004054909973737778445441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08U ^ 2) = (q11EdgeS003G027082P08U * q11EdgeS003G027082P08U) := pow_two q11EdgeS003G027082P08U
  have hBridge8 : (q11EdgeS003G027082P08U ^ 2) = N3.frac (19452010036004054909973737778445441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19452010036004054909973737778445441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P08U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P08LogArgument = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 = (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P08U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P08AtanArgument_exact : q11EdgeS003G027082P08U / q11EdgeS003G027082Y = q11EdgeS003G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P08U = N3.frac (139470462951852479) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139470462951852479 : Int) * 25725544500521 * (48764920250000000 : Int) = (139470462951852479 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P08U / q11EdgeS003G027082Y) = N3.frac (139470462951852479) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P08AtanArgument = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139470462951852479 : Int) * 48764920250000000 = (139470462951852479 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P08U / q11EdgeS003G027082Y) = q11EdgeS003G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P08LogK : Int := 0
def q11EdgeS003G027082P08LogDown : Rat := ((1450724511441 : Rat) / 1099511627776)
def q11EdgeS003G027082P08LogUp : Rat := ((725362255721 : Rat) / 549755813888)
def q11EdgeS003G027082P08LogY : Rat := ((351212883665 : Rat) / 2550236139217)
theorem q11EdgeS003G027082P08LogK_exact : logRed q11EdgeS003G027082P08LogArgument = q11EdgeS003G027082P08LogK := by
  have hBridge1 : q11EdgeS003G027082P08LogArgument = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3964728915155252896741828506724161 : Int) * 21830027482992914972473737778445441 + (-5231167432097947008129994896773759 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P08LogArgument.num = (21830027482992914972473737778445441 : Int) ∧ q11EdgeS003G027082P08LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (3964728915155252896741828506724161) (-5231167432097947008129994896773759) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 114 ≤ 21830027482992914972473737778445441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21830027482992914972473737778445441 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21830027482992914972473737778445441 = 114 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33090181992414313368463572050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21830027482992914972473737778445441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P08LogArgument / pow2z (1 : Int)) = N3.frac (21830027482992914972473737778445441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33090181992414313368463572050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33090181992414313368463572049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (21830027482992914972473737778445441 : Int) * 3 ≤ (4 : Int) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66870645520678508556433074864663677 rfl
  have hBridge42 : (q11EdgeS003G027082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (33090181992414313368463572050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33090181992414313368463572049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (21830027482992914972473737778445441 : Int) * 3 < (2 : Int) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690281535849881819505930764663676 rfl
  have hBridge46 : (q11EdgeS003G027082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (114 : Int) - 113 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21830027482992914972473737778445441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G027082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS003G027082P08LogDown_exact : rdn (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK) = q11EdgeS003G027082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogArgument = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21830027482992914972473737778445441 : Int) * 1 * (16545090996207156684231786025000000 : Int) = (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK) = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16545090996207156684231786025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1450724511441 : Int) * 16545090996207156684231786025000000 ≤ (21830027482992914972473737778445441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840732899866368668556468691169216 rfl
  have hInt18 : (21830027482992914972473737778445441 : Int) * 1099511627776 < ((1450724511441 : Int)+1) * 16545090996207156684231786025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15704358096340788015675317333830783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK)) = N3.frac (1450724511441) 1099511627776 := root129_rdn_cert (1450724511441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P08LogDown = N3.frac (1450724511441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450724511441 : Int) * 1099511627776 = (1450724511441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK)) = q11EdgeS003G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P08LogUp_exact : rup (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK) = q11EdgeS003G027082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogArgument = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21830027482992914972473737778445441 : Int) * 1 * (16545090996207156684231786025000000 : Int) = (21830027482992914972473737778445441 : Int) * 16545090996207156684231786025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK) = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16545090996207156684231786025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1450724511442 : Int)-1) * 16545090996207156684231786025000000 < (21830027482992914972473737778445441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840732899866368668556468691169215 rfl
  have hInt18 : (21830027482992914972473737778445441 : Int) * 1099511627776 ≤ (1450724511442 : Int) * 16545090996207156684231786025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15704358096340788015675317333830784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK)) = N3.frac (1450724511442) 1099511627776 := root129_rup_cert (1450724511442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P08LogUp = N3.frac (725362255721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450724511442 : Int) * 549755813888 = (725362255721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P08LogArgument / pow2z q11EdgeS003G027082P08LogK)) = q11EdgeS003G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P08LogY_exact : logCoordinate q11EdgeS003G027082P08LogDown = q11EdgeS003G027082P08LogY := by
  have hBridge1 : q11EdgeS003G027082P08LogDown = N3.frac (1450724511441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1450724511441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (351212883665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P08LogDown - (1 : Rat)) = N3.frac (351212883665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1450724511441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2550236139217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P08LogDown + (1 : Rat)) = N3.frac (2550236139217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351212883665 : Int) * 1099511627776 * (2550236139217 : Int) = (351212883665 : Int) * 1099511627776 * (2550236139217 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P08LogDown - (1 : Rat)) / (q11EdgeS003G027082P08LogDown + (1 : Rat))) = N3.frac (351212883665) (2550236139217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P08LogDown = ((q11EdgeS003G027082P08LogDown - (1 : Rat)) / (q11EdgeS003G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P08LogDown = N3.frac (351212883665) (2550236139217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt23 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351212883665 : Int) * 2550236139217 = (351212883665 : Int) * 2550236139217 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P08LogDown = q11EdgeS003G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P08LogH0 : Rat := ((1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876 : Rat) / 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451)
def q11EdgeS003G027082P08LogH1 : Rat := ((59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873 : Rat) / 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859)
def q11EdgeS003G027082P08LogH2 : Rat := ((27608863634369490331023516032663643290265146269899780414343820348788925297056 : Rat) / 136171924018679857137641114909959669017190253275551645005662680823563540464655)
def q11EdgeS003G027082P08LogH3 : Rat := ((4250249547973443277152787648373638916449450488642479 : Rat) / 29312632140779526312584073970096716554040918383531253)
def q11EdgeS003G027082P08LogH4 : Rat := ((72650902430323291273594004 : Rat) / 643866732211074550731935811)
def q11EdgeS003G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P08LogP1 : Rat := ((123350489652284823832225 : Rat) / 6503704365768429805373089)
def q11EdgeS003G027082P08LogP2 : Rat := ((15215343297458425399443106817886803334948450625 : Rat) / 42298170477315333784392603131452693440174485401921)
def q11EdgeS003G027082P08LogP3 : Rat := ((1876820045969106752520821990927360445339648493274610360479838696390625 : Rat) / 275094795997333044722507302848403371751899501566771000011439759239522303969)
def q11EdgeS003G027082P08LogP4 : Rat := ((231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625 : Rat) / 1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241)
def q11EdgeS003G027082P08LogP5 : Rat := ((28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625 : Rat) / 11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449)
def q11EdgeS003G027082P08LogP6 : Rat := ((3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625 : Rat) / 75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961)
theorem q11EdgeS003G027082P08LogH6_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 6 0 = q11EdgeS003G027082P08LogH6 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P08LogH5_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 5 1 = q11EdgeS003G027082P08LogH5 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6503704365768429805373089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH6)) = q11EdgeS003G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 5 0 q11EdgeS003G027082P08LogH6 q11EdgeS003G027082P08LogH5 q11EdgeS003G027082P08LogH6_exact hBridge32
theorem q11EdgeS003G027082P08LogH4_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 4 2 = q11EdgeS003G027082P08LogH4 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH4 = N3.frac (72650902430323291273594004) (643866732211074550731935811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71540748023452727859103979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (1 : Int) * (71540748023452727859103979 : Int) = (123350489652284823832225 : Int) * 6503704365768429805373089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH5) = N3.frac (123350489652284823832225) (71540748023452727859103979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71540748023452727859103979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643866732211074550731935811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71540748023452727859103979 + (123350489652284823832225 : Int) * 9) * (643866732211074550731935811 : Int) = (72650902430323291273594004 : Int) * 9 * 71540748023452727859103979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH5)) = N3.frac (72650902430323291273594004) (643866732211074550731935811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643866732211074550731935811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643866732211074550731935811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72650902430323291273594004 : Int) * 643866732211074550731935811 = (72650902430323291273594004 : Int) * 643866732211074550731935811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH5)) = q11EdgeS003G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 4 1 q11EdgeS003G027082P08LogH5 q11EdgeS003G027082P08LogH4 q11EdgeS003G027082P08LogH5_exact hBridge32
theorem q11EdgeS003G027082P08LogH3_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 3 3 = q11EdgeS003G027082P08LogH3 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH3 = N3.frac (4250249547973443277152787648373638916449450488642479) (29312632140779526312584073970096716554040918383531253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH4 = N3.frac (72650902430323291273594004) (643866732211074550731935811) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643866732211074550731935811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4187518877254218044654867710013816650577274054790179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (72650902430323291273594004 : Int) * (4187518877254218044654867710013816650577274054790179 : Int) = (8961524388460747499702848337117466553168061978900 : Int) * 6503704365768429805373089 * 643866732211074550731935811 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH4) = N3.frac (8961524388460747499702848337117466553168061978900) (4187518877254218044654867710013816650577274054790179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4187518877254218044654867710013816650577274054790179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29312632140779526312584073970096716554040918383531253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4187518877254218044654867710013816650577274054790179 + (8961524388460747499702848337117466553168061978900 : Int) * 7) * (29312632140779526312584073970096716554040918383531253 : Int) = (4250249547973443277152787648373638916449450488642479 : Int) * 7 * 4187518877254218044654867710013816650577274054790179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH4)) = N3.frac (4250249547973443277152787648373638916449450488642479) (29312632140779526312584073970096716554040918383531253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29312632140779526312584073970096716554040918383531253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29312632140779526312584073970096716554040918383531253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4250249547973443277152787648373638916449450488642479 : Int) * 29312632140779526312584073970096716554040918383531253 = (4250249547973443277152787648373638916449450488642479 : Int) * 29312632140779526312584073970096716554040918383531253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH4)) = q11EdgeS003G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 3 2 q11EdgeS003G027082P08LogH4 q11EdgeS003G027082P08LogH3 q11EdgeS003G027082P08LogH4_exact hBridge32
theorem q11EdgeS003G027082P08LogH2_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 2 4 = q11EdgeS003G027082P08LogH2 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH2 = N3.frac (27608863634369490331023516032663643290265146269899780414343820348788925297056) (136171924018679857137641114909959669017190253275551645005662680823563540464655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH3 = N3.frac (4250249547973443277152787648373638916449450488642479) (29312632140779526312584073970096716554040918383531253) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29312632140779526312584073970096716554040918383531253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27234384803735971427528222981991933803438050655110329001132536164712708092931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (4250249547973443277152787648373638916449450488642479 : Int) * (27234384803735971427528222981991933803438050655110329001132536164712708092931 : Int) = (74895766126703780699058610134341897365419122957890282642256836815243440825 : Int) * 6503704365768429805373089 * 29312632140779526312584073970096716554040918383531253 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH3) = N3.frac (74895766126703780699058610134341897365419122957890282642256836815243440825) (27234384803735971427528222981991933803438050655110329001132536164712708092931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27234384803735971427528222981991933803438050655110329001132536164712708092931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136171924018679857137641114909959669017190253275551645005662680823563540464655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27234384803735971427528222981991933803438050655110329001132536164712708092931 + (74895766126703780699058610134341897365419122957890282642256836815243440825 : Int) * 5) * (136171924018679857137641114909959669017190253275551645005662680823563540464655 : Int) = (27608863634369490331023516032663643290265146269899780414343820348788925297056 : Int) * 5 * 27234384803735971427528222981991933803438050655110329001132536164712708092931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH3)) = N3.frac (27608863634369490331023516032663643290265146269899780414343820348788925297056) (136171924018679857137641114909959669017190253275551645005662680823563540464655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136171924018679857137641114909959669017190253275551645005662680823563540464655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136171924018679857137641114909959669017190253275551645005662680823563540464655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27608863634369490331023516032663643290265146269899780414343820348788925297056 : Int) * 136171924018679857137641114909959669017190253275551645005662680823563540464655 = (27608863634369490331023516032663643290265146269899780414343820348788925297056 : Int) * 136171924018679857137641114909959669017190253275551645005662680823563540464655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH3)) = q11EdgeS003G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 2 3 q11EdgeS003G027082P08LogH3 q11EdgeS003G027082P08LogH2 q11EdgeS003G027082P08LogH3_exact hBridge32
theorem q11EdgeS003G027082P08LogH1_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 1 5 = q11EdgeS003G027082P08LogH1 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH1 = N3.frac (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873) (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH2 = N3.frac (27608863634369490331023516032663643290265146269899780414343820348788925297056) (136171924018679857137641114909959669017190253275551645005662680823563540464655) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136171924018679857137641114909959669017190253275551645005662680823563540464655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (27608863634369490331023516032663643290265146269899780414343820348788925297056 : Int) * (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) = (681113369608527318193029765682687005463097428891580598014706540785546953171439230381051747286085920 : Int) * 6503704365768429805373089 * 136171924018679857137641114909959669017190253275551645005662680823563540464655 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH2) = N3.frac (681113369608527318193029765682687005463097428891580598014706540785546953171439230381051747286085920) (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 + (681113369608527318193029765682687005463097428891580598014706540785546953171439230381051747286085920 : Int) * 3) * (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) = (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873 : Int) * 3 * 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH2)) = N3.frac (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873) (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873 : Int) * 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 = (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873 : Int) * 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH2)) = q11EdgeS003G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 1 4 q11EdgeS003G027082P08LogH2 q11EdgeS003G027082P08LogH1 q11EdgeS003G027082P08LogH2_exact hBridge32
theorem q11EdgeS003G027082P08LogH0_exact : hsum (q11EdgeS003G027082P08LogY ^ 2) 0 6 = q11EdgeS003G027082P08LogH0 := by
  have hBridge1 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt2 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge6 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge8 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P08LogH0 = N3.frac (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876) (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P08LogH1 = N3.frac (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873) (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859) := rfl
  have hInt19 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123350489652284823832225 : Int) * (59722575818633533549833439817768150383524683909228032086857778756336538845129886326995848333332263873 : Int) * (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) = (7366808970524151521833935864153731667957491984070588883212182525819569760849621041469700148089196448538184516796542780707425 : Int) * 6503704365768429805373089 * 177124387347075018694921230156256390134184759441009354466529216646652975675875341289844389758138533859 := rfl
  have hBridge23 : ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH1) = N3.frac (7366808970524151521833935864153731667957491984070588883212182525819569760849621041469700148089196448538184516796542780707425) (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 + (7366808970524151521833935864153731667957491984070588883212182525819569760849621041469700148089196448538184516796542780707425 : Int) * 1) * (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) = (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876 : Int) * 1 * 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH1)) = N3.frac (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876) (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876 : Int) * 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 = (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876 : Int) * 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P08LogY ^ 2) * q11EdgeS003G027082P08LogH1)) = q11EdgeS003G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 0 5 q11EdgeS003G027082P08LogH1 q11EdgeS003G027082P08LogH0 q11EdgeS003G027082P08LogH1_exact hBridge32
theorem q11EdgeS003G027082P08LogP0_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P08LogP0 := by
  have hBridge1 : q11EdgeS003G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P08LogP1_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P08LogP1 := by
  have hBridge1 : q11EdgeS003G027082P08LogP1 = N3.frac (123350489652284823832225) (6503704365768429805373089) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123350489652284823832225 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 1 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP0 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123350489652284823832225 : Int) * 6503704365768429805373089 = (123350489652284823832225 : Int) * 6503704365768429805373089 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP0 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 0 q11EdgeS003G027082P08LogP0 q11EdgeS003G027082P08LogP1 q11EdgeS003G027082P08LogP0_exact hBridge19
theorem q11EdgeS003G027082P08LogP2_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P08LogP2 := by
  have hBridge1 : q11EdgeS003G027082P08LogP2 = N3.frac (15215343297458425399443106817886803334948450625) (42298170477315333784392603131452693440174485401921) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP1 = N3.frac (123350489652284823832225) (6503704365768429805373089) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42298170477315333784392603131452693440174485401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123350489652284823832225 : Int) * (123350489652284823832225 : Int) * (42298170477315333784392603131452693440174485401921 : Int) = (15215343297458425399443106817886803334948450625 : Int) * 6503704365768429805373089 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP1 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (15215343297458425399443106817886803334948450625) (42298170477315333784392603131452693440174485401921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42298170477315333784392603131452693440174485401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42298170477315333784392603131452693440174485401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15215343297458425399443106817886803334948450625 : Int) * 42298170477315333784392603131452693440174485401921 = (15215343297458425399443106817886803334948450625 : Int) * 42298170477315333784392603131452693440174485401921 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP1 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 1 q11EdgeS003G027082P08LogP1 q11EdgeS003G027082P08LogP2 q11EdgeS003G027082P08LogP1_exact hBridge19
theorem q11EdgeS003G027082P08LogP3_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P08LogP3 := by
  have hBridge1 : q11EdgeS003G027082P08LogP3 = N3.frac (1876820045969106752520821990927360445339648493274610360479838696390625) (275094795997333044722507302848403371751899501566771000011439759239522303969) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP2 = N3.frac (15215343297458425399443106817886803334948450625) (42298170477315333784392603131452693440174485401921) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (42298170477315333784392603131452693440174485401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275094795997333044722507302848403371751899501566771000011439759239522303969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15215343297458425399443106817886803334948450625 : Int) * (123350489652284823832225 : Int) * (275094795997333044722507302848403371751899501566771000011439759239522303969 : Int) = (1876820045969106752520821990927360445339648493274610360479838696390625 : Int) * 42298170477315333784392603131452693440174485401921 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP2 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (1876820045969106752520821990927360445339648493274610360479838696390625) (275094795997333044722507302848403371751899501566771000011439759239522303969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275094795997333044722507302848403371751899501566771000011439759239522303969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275094795997333044722507302848403371751899501566771000011439759239522303969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1876820045969106752520821990927360445339648493274610360479838696390625 : Int) * 275094795997333044722507302848403371751899501566771000011439759239522303969 = (1876820045969106752520821990927360445339648493274610360479838696390625 : Int) * 275094795997333044722507302848403371751899501566771000011439759239522303969 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP2 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 2 q11EdgeS003G027082P08LogP2 q11EdgeS003G027082P08LogP3 q11EdgeS003G027082P08LogP2_exact hBridge19
theorem q11EdgeS003G027082P08LogP4_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P08LogP4 := by
  have hBridge1 : q11EdgeS003G027082P08LogP4 = N3.frac (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625) (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP3 = N3.frac (1876820045969106752520821990927360445339648493274610360479838696390625) (275094795997333044722507302848403371751899501566771000011439759239522303969) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (275094795997333044722507302848403371751899501566771000011439759239522303969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1876820045969106752520821990927360445339648493274610360479838696390625 : Int) * (123350489652284823832225 : Int) * (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 : Int) = (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625 : Int) * 275094795997333044722507302848403371751899501566771000011439759239522303969 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP3 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625) (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625 : Int) * 1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 = (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625 : Int) * 1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP3 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 3 q11EdgeS003G027082P08LogP3 q11EdgeS003G027082P08LogP4 q11EdgeS003G027082P08LogP3_exact hBridge19
theorem q11EdgeS003G027082P08LogP5_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P08LogP5 := by
  have hBridge1 : q11EdgeS003G027082P08LogP5 = N3.frac (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625) (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP4 = N3.frac (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625) (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231506671659513029866392599555632517695105408078632738190289254535926515159668326088062890625 : Int) * (123350489652284823832225 : Int) * (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 : Int) = (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625 : Int) * 1789135225728030491867891213699559496304896560010195499661911279259120966422983245351963532910490241 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP4 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625) (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625 : Int) * 11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 = (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625 : Int) * 11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP4 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 4 q11EdgeS003G027082P08LogP4 q11EdgeS003G027082P08LogP5 q11EdgeS003G027082P08LogP4_exact hBridge19
theorem q11EdgeS003G027082P08LogP6_exact : (q11EdgeS003G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P08LogP6 := by
  have hBridge1 : q11EdgeS003G027082P08LogP6 = N3.frac (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625) (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961) := rfl
  have hBridge2 : q11EdgeS003G027082P08LogP5 = N3.frac (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625) (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449) := rfl
  have hBridge3 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hInt4 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge8 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge10 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge9.trans hBridge8
  have hInt11 : (11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28556461306971662275301344595600295492206621616026369820903978549150300967193250038866529521160623327834623525390625 : Int) * (123350489652284823832225 : Int) * (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 : Int) = (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625 : Int) * 11636006578517477046106629216014715793980222625571217752725231289655002874409924255084761935296637424668239785876074898524449 * 6503704365768429805373089 := rfl
  have hBridge15 : (q11EdgeS003G027082P08LogP5 * (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625) (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625 : Int) * 75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 = (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625 : Int) * 75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 := rfl
  have hBridge19 : (q11EdgeS003G027082P08LogP5 * (q11EdgeS003G027082P08LogY ^ 2)) = q11EdgeS003G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08LogY ^ 2) 5 q11EdgeS003G027082P08LogP5 q11EdgeS003G027082P08LogP6 q11EdgeS003G027082P08LogP5_exact hBridge19
def q11EdgeS003G027082P08LogPositive : QI := ⟨((152390655867 : Rat) / 549755813888), ((76195327941 : Rat) / 274877906944)⟩
theorem q11EdgeS003G027082P08LogPositive_exact : logPos q11EdgeS003G027082P08LogArgument q11EdgeS003G027082P08LogK = q11EdgeS003G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P08LogArgument q11EdgeS003G027082P08LogK q11EdgeS003G027082P08LogDown q11EdgeS003G027082P08LogUp q11EdgeS003G027082P08LogY q11EdgeS003G027082P08LogH0 q11EdgeS003G027082P08LogP6 q11EdgeS003G027082P08LogPositive
    q11EdgeS003G027082P08LogDown_exact q11EdgeS003G027082P08LogUp_exact q11EdgeS003G027082P08LogY_exact q11EdgeS003G027082P08LogH0_exact q11EdgeS003G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08LogDown = N3.frac (1450724511441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P08LogUp = N3.frac (725362255721) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082P08LogY = N3.frac (351212883665) (2550236139217) := rfl
  have hBridge7 : q11EdgeS003G027082P08LogH0 = N3.frac (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876) (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451) := rfl
  have hBridge8 : q11EdgeS003G027082P08LogP6 = N3.frac (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625) (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1450724511441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450724511440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2550236139217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2550236139216 rfl
  have hInt15 : (0 : Int) * 2550236139217 ≤ (351212883665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351212883665 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351212883665 : Int) * (1159331460243754379086390228249610595271999531915621146403010080201664854327432122294861131742456301490693923318527957734627876 : Int) * (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) = (407172145275764279284902680219023282578816170634615504287854312503689638222219589785729115489993543756797250970592590358901897155654045540 : Int) * 2550236139217 * 1151964651273230227564556292385456863604042039931550557519797897675845284566582501253391431594367105042155738801731414953920451 := rfl
  have hBridge21 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0) = N3.frac (407172145275764279284902680219023282578816170634615504287854312503689638222219589785729115489993543756797250970592590358901897155654045540) (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (407172145275764279284902680219023282578816170634615504287854312503689638222219589785729115489993543756797250970592590358901897155654045540 : Int) * (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) = (814344290551528558569805360438046565157632341269231008575708625007379276444439179571458230979987087513594501941185180717803794311308091080 : Int) * 1 * 2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) = N3.frac (814344290551528558569805360438046565157632341269231008575708625007379276444439179571458230979987087513594501941185180717803794311308091080) (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (192994594643462986770944769102002103198946314664568177513713742941086604692273917191385013450131683172611453357249605672422305275393174781957732647595370251771537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351212883665 : Int) * (3522453484951479983691033882680010165773989295329972930542738452441639130930574764642442552987298577963437595702015638303854397402587890625 : Int) * (192994594643462986770944769102002103198946314664568177513713742941086604692273917191385013450131683172611453357249605672422305275393174781957732647595370251771537 : Int) = (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 2550236139217 * 75677146784814284964001158821635635104867981735871646463649143534654749297023367369797492596384866491453926231340298515086433922431141040618033152961 := rfl
  have hBridge31 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) = N3.frac (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625) (192994594643462986770944769102002103198946314664568177513713742941086604692273917191385013450131683172611453357249605672422305275393174781957732647595370251771537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2550236139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (351212883665 : Int) * (351212883665 : Int) * (6503704365768429805373089 : Int) = (123350489652284823832225 : Int) * 2550236139217 * 2550236139217 := rfl
  have hBridge36 : (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) = N3.frac (123350489652284823832225) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082P08LogY ^ 2) = (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogY) := pow_two q11EdgeS003G027082P08LogY
  have hBridge38 : (q11EdgeS003G027082P08LogY ^ 2) = N3.frac (123350489652284823832225) (6503704365768429805373089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6503704365768429805373089 - (123350489652284823832225 : Int) * 1) * (6503704365768429805373089 : Int) = (6380353876116144981540864 : Int) * 1 * 6503704365768429805373089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2)) = N3.frac (6380353876116144981540864) (6503704365768429805373089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (192994594643462986770944769102002103198946314664568177513713742941086604692273917191385013450131683172611453357249605672422305275393174781957732647595370251771537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6503704365768429805373089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (189334222583069887053347360316672398002761798115687952163131704372167129465074578818808050112982316243667005968839406900522625990182741088935104214553285321818112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6380353876116144981540864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 6503704365768429805373089 * (189334222583069887053347360316672398002761798115687952163131704372167129465074578818808050112982316243667005968839406900522625990182741088935104214553285321818112 : Int) = (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 192994594643462986770944769102002103198946314664568177513713742941086604692273917191385013450131683172611453357249605672422305275393174781957732647595370251771537 * (6380353876116144981540864 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))) = N3.frac (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625) (189334222583069887053347360316672398002761798115687952163131704372167129465074578818808050112982316243667005968839406900522625990182741088935104214553285321818112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189334222583069887053347360316672398002761798115687952163131704372167129465074578818808050112982316243667005968839406900522625990182741088935104214553285321818112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * (94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 : Int) = (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 1 * 189334222583069887053347360316672398002761798115687952163131704372167129465074578818808050112982316243667005968839406900522625990182741088935104214553285321818112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2)))) = N3.frac (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625) (94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G027082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G027082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G027082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((725362255721 : Int) * 1099511627776 - (1450724511441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1450724511441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1450724511441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1450724511441 : Int) = (1 : Int) * 1099511627776 * (1450724511441 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) / q11EdgeS003G027082P08LogDown) = N3.frac (1) (1450724511441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((814344290551528558569805360438046565157632341269231008575708625007379276444439179571458230979987087513594501941185180717803794311308091080 : Int) * 94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 - (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867) * (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) = (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895 : Int) * 2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 * 94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) = N3.frac (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895) (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895 : Int) * 1 + (0 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) * (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) = (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogK : Rat) * L2.lo)) = N3.frac (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895) (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((814344290551528558569805360438046565157632341269231008575708625007379276444439179571458230979987087513594501941185180717803794311308091080 : Int) * 94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 + (1237131046025637967681655180341267668772997467063681110642305925407907539293431658005950931683773693684892740922779322381622332396053779000015869140625 : Int) * 2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867) * (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) = (865967458493074894350440373326390759773938555745409735213856439153919557305071495247256222055378322253317078467101776883321066617181770167104448675337891823956145 : Int) * 2937781884777500418928616371722751327036265936110798440757733277610960895870096073172360027936887320767292345352567805507068670916379426867 * 94667111291534943526673680158336199001380899057843976081565852186083564732537289409404025056491158121833502984419703450261312995091370544467552107276642660909056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) = N3.frac (865967458493074894350440373326390759773938555745409735213856439153919557305071495247256222055378322253317078467101776883321066617181770167104448675337891823956145) (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1450724511441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((865967458493074894350440373326390759773938555745409735213856439153919557305071495247256222055378322253317078467101776883321066617181770167104448675337891823956145 : Int) * 1450724511441 + (1 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) * (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) = (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 * 1450724511441 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) / q11EdgeS003G027082P08LogDown)) = N3.frac (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673) (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673 : Int) * 1 + (0 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) * (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Int) = (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) / q11EdgeS003G027082P08LogDown)) + ((q11EdgeS003G027082P08LogK : Rat) * L2.hi)) = N3.frac (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673) (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (304781311734 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 ≤ (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1405416792544049296191481871219007288043556050792045596442129359716127612058588486116615954089146040043268821296561679815929356935725027159889666622256286519001088 rfl
  have hInt114 : (865967458411424245312748267459401517871414889606391902387653485851527366228149597653889732626985560762188014683898855982417631339994696228964899261336844460674895 : Int) * 1099511627776 < ((304781311734 : Int)+1) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1718597880076603840188749574006087279002013618116805614249543762424630024115142064393716872775062177977236777189288534042693971902290200807539552917872921290997759 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogK : Rat) * L2.lo))) = N3.frac (304781311734) 1099511627776 := root129_rdn_cert (304781311734 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((304781311764 : Int)-1) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 < (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2952536234213943495972544379053368902811920022116241724711524673399626215286635090255594525122817990313875525343958761257007999241114568088127754683351110699188223 rfl
  have hInt118 : (865967458495228311245228743167188576379818772684718341131988442095445275984355542787974630434881820372336014342469470920613511001484763001393436150814540569194673 : Int) * 1099511627776 ≤ (304781311764 : Int) * 3124014672620653136380231445225094567045569668908851210691673122140757636173730550510332826864208218020505598485850213858623328838015227967429219540129207809998848 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171478438406709640407687066171725664233649646792609485980148448741131420887095460254738301741390227706630073141891452601615329596900659879301464856778097110810624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) / q11EdgeS003G027082P08LogDown)) + ((q11EdgeS003G027082P08LogK : Rat) * L2.hi))) = N3.frac (304781311764) 1099511627776 := root129_rup_cert (304781311764 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082P08LogPositive.lo = N3.frac (152390655867) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G027082P08LogPositive.hi = N3.frac (76195327941) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (304781311734 : Int) * 549755813888 = (152390655867 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogK : Rat) * L2.lo))) = q11EdgeS003G027082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (304781311764 : Int) * 274877906944 = (76195327941 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P08LogY * q11EdgeS003G027082P08LogP6) / ((1 : Rat) - (q11EdgeS003G027082P08LogY ^ 2))))) + ((q11EdgeS003G027082P08LogUp - q11EdgeS003G027082P08LogDown) / q11EdgeS003G027082P08LogDown)) + ((q11EdgeS003G027082P08LogK : Rat) * L2.hi))) = q11EdgeS003G027082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082P08LogValue : QI := ⟨((152390655867 : Rat) / 549755813888), ((76195327941 : Rat) / 274877906944)⟩
theorem q11EdgeS003G027082P08LogValue_exact : logI q11EdgeS003G027082P08LogArgument = q11EdgeS003G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P08LogArgument q11EdgeS003G027082P08LogK q11EdgeS003G027082P08LogPositive q11EdgeS003G027082P08LogValue q11EdgeS003G027082P08LogK_exact q11EdgeS003G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08LogArgument = N3.frac (21830027482992914972473737778445441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (21830027482992914972473737778445441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21830027482992914972473737778445440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P08LogPositive.lo = N3.frac (152390655867) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G027082P08LogPositive.hi = N3.frac (76195327941) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G027082P08LogValue.lo = N3.frac (152390655867) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G027082P08LogValue.hi = N3.frac (76195327941) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (152390655867 : Int) * 549755813888 = (152390655867 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G027082P08LogPositive.lo = q11EdgeS003G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76195327941 : Int) * 274877906944 = (76195327941 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G027082P08LogPositive.hi = q11EdgeS003G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P08AtanMagnitude : Rat := ((139470462951852479 : Rat) / 48764920250000000)
def q11EdgeS003G027082P08AtanReduced : Rat := ((48764920250000000 : Rat) / 139470462951852479)
def q11EdgeS003G027082P08AtanRatio : Rat := ((55589218048147521 : Rat) / 606646772057409916)
def q11EdgeS003G027082P08AtanDown : Rat := ((12594023911 : Rat) / 137438953472)
def q11EdgeS003G027082P08AtanUp : Rat := ((100752191289 : Rat) / 1099511627776)
def q11EdgeS003G027082P08AtanIndex : Nat := 1
theorem q11EdgeS003G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P08AtanArgument = q11EdgeS003G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P08AtanArgument = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (139470462951852479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139470462951852479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P08AtanMagnitude = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139470462951852479 : Int) * 48764920250000000 = (139470462951852479 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082P08AtanArgument = q11EdgeS003G027082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P08AtanMagnitude = q11EdgeS003G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P08AtanMagnitude = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (139470462951852479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90705542701852478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (139470462951852479 : Int) = (48764920250000000 : Int) * 1 * (139470462951852479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P08AtanMagnitude) = N3.frac (48764920250000000) (139470462951852479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P08AtanReduced = N3.frac (48764920250000000) (139470462951852479) := rfl
  have hInt14 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 139470462951852479 = (48764920250000000 : Int) * 139470462951852479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P08AtanMagnitude) = q11EdgeS003G027082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P08AtanIndex_exact : atIdx q11EdgeS003G027082P08AtanReduced = q11EdgeS003G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P08AtanReduced = N3.frac (48764920250000000) (139470462951852479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (139470462951852479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139470462951852478 rfl
  have hInt12 : (1 : Int) * 139470462951852479 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250648899048147521 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (139470462951852479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139470462951852478 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 139470462951852479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28292026855557436 rfl
  have hBridge25 : q11EdgeS003G027082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P08AtanIndex]
theorem q11EdgeS003G027082P08AtanRatio_exact : (q11EdgeS003G027082P08AtanReduced - (q11EdgeS003G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P08AtanReduced * ((q11EdgeS003G027082P08AtanIndex : Rat) / 4)) = q11EdgeS003G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P08AtanReduced = N3.frac (48764920250000000) (139470462951852479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557881851807409916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 139470462951852479) * (557881851807409916 : Int) = (55589218048147521 : Int) * 139470462951852479 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P08AtanReduced - ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (55589218048147521) (557881851807409916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (139470462951852479 : Int) = (12191230062500000 : Int) * 139470462951852479 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P08AtanReduced * ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (139470462951852479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 139470462951852479 + (12191230062500000 : Int) * 1) * (139470462951852479 : Int) = (151661693014352479 : Int) * 1 * 139470462951852479 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P08AtanReduced * ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (151661693014352479) (139470462951852479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (557881851807409916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139470462951852479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (606646772057409916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151661693014352479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (55589218048147521 : Int) * 139470462951852479 * (606646772057409916 : Int) = (55589218048147521 : Int) * 557881851807409916 * (151661693014352479 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P08AtanReduced - ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P08AtanReduced * ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (55589218048147521) (606646772057409916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P08AtanRatio = N3.frac (55589218048147521) (606646772057409916) := rfl
  have hInt35 : (606646772057409916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (606646772057409916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (55589218048147521 : Int) * 606646772057409916 = (55589218048147521 : Int) * 606646772057409916 := rfl
  have hBridge38 : ((q11EdgeS003G027082P08AtanReduced - ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P08AtanReduced * ((q11EdgeS003G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P08AtanDown_exact : rdn q11EdgeS003G027082P08AtanRatio = q11EdgeS003G027082P08AtanDown := by
  have hBridge1 : q11EdgeS003G027082P08AtanRatio = N3.frac (55589218048147521) (606646772057409916) := rfl
  have hInt2 : 0 < (606646772057409916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100752191288 : Int) * 606646772057409916 ≤ (55589218048147521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337781181429131488 rfl
  have hInt4 : (55589218048147521 : Int) * 1099511627776 < ((100752191288 : Int)+1) * 606646772057409916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268865590628278427 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P08AtanRatio) = N3.frac (100752191288) 1099511627776 := root129_rdn_cert (100752191288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100752191288 : Int) * 137438953472 = (12594023911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P08AtanRatio) = q11EdgeS003G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P08AtanUp_exact : rup q11EdgeS003G027082P08AtanRatio = q11EdgeS003G027082P08AtanUp := by
  have hBridge1 : q11EdgeS003G027082P08AtanRatio = N3.frac (55589218048147521) (606646772057409916) := rfl
  have hInt2 : 0 < (606646772057409916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100752191289 : Int)-1) * 606646772057409916 < (55589218048147521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337781181429131487 rfl
  have hInt4 : (55589218048147521 : Int) * 1099511627776 ≤ (100752191289 : Int) * 606646772057409916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268865590628278428 rfl
  have hBridge5 : (rup q11EdgeS003G027082P08AtanRatio) = N3.frac (100752191289) 1099511627776 := root129_rup_cert (100752191289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P08AtanUp = N3.frac (100752191289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100752191289 : Int) * 1099511627776 = (100752191289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P08AtanRatio) = q11EdgeS003G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P08AtanH0 : Rat := ((1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891 : Rat) / (495 * 2 ^ 370))
def q11EdgeS003G027082P08AtanH1 : Rat := ((20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709 : Rat) / (495 * 2 ^ 296))
def q11EdgeS003G027082P08AtanH2 : Rat := ((663282650726113252919509300551080773678486047838450643423299968668611 : Rat) / (495 * 2 ^ 222))
def q11EdgeS003G027082P08AtanH3 : Rat := ((35095269618860393681305450739357984351858031199 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G027082P08AtanH4 : Rat := ((206356640301826831779335 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P08AtanP1 : Rat := ((158609438270839735921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G027082P08AtanP2 : Rat := ((25156953908591320678350607349757017718241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G027082P08AtanP3 : Rat := ((3990130328047075497650610664340735093304399720882910424634961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G027082P08AtanP4 : Rat := ((632872329958988126564576705267931681910319466890176201927046087731948810064134081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G027082P08AtanP5 : Rat := ((100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G027082P08AtanP6 : Rat := ((15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G027082P08AtanH6_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 6 0 = q11EdgeS003G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P08AtanH5_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 5 1 = q11EdgeS003G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-158609438270839735921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH6)) = q11EdgeS003G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 5 0 q11EdgeS003G027082P08AtanH6 q11EdgeS003G027082P08AtanH5 q11EdgeS003G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_79b91898c8f54fcd : q11EdgeS003G027082P08AtanH4 = N3.frac (206356640301826831779335) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanH4_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 4 2 = q11EdgeS003G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH4 = N3.frac (206356640301826831779335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_79b91898c8f54fcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-158609438270839735921 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-158609438270839735921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH5) = N3.frac (-158609438270839735921) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-158609438270839735921 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206356640301826831779335 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH5)) = N3.frac (206356640301826831779335) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206356640301826831779335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206356640301826831779335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH5)) = q11EdgeS003G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 4 1 q11EdgeS003G027082P08AtanH5 q11EdgeS003G027082P08AtanH4 q11EdgeS003G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79ee1f8d2091afe5 : q11EdgeS003G027082P08AtanH3 = N3.frac (35095269618860393681305450739357984351858031199) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanH3_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 3 3 = q11EdgeS003G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH3 = N3.frac (35095269618860393681305450739357984351858031199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79ee1f8d2091afe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH4 = N3.frac (206356640301826831779335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_79b91898c8f54fcd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-158609438270839735921 : Int) * (206356640301826831779335 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-32730110801730482126732429216717181944992535 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH4) = N3.frac (-32730110801730482126732429216717181944992535) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-32730110801730482126732429216717181944992535 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35095269618860393681305450739357984351858031199 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH4)) = N3.frac (35095269618860393681305450739357984351858031199) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35095269618860393681305450739357984351858031199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35095269618860393681305450739357984351858031199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH4)) = q11EdgeS003G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 3 2 q11EdgeS003G027082P08AtanH4 q11EdgeS003G027082P08AtanH3 q11EdgeS003G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d6023e6e88feecbb : q11EdgeS003G027082P08AtanH2 = N3.frac (663282650726113252919509300551080773678486047838450643423299968668611) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanH2_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 2 4 = q11EdgeS003G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH2 = N3.frac (663282650726113252919509300551080773678486047838450643423299968668611) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6023e6e88feecbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH3 = N3.frac (35095269618860393681305450739357984351858031199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79ee1f8d2091afe5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-158609438270839735921 : Int) * (35095269618860393681305450739357984351858031199 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-795205857173016399699864570531017098806655323885705096802876999897 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH3) = N3.frac (-795205857173016399699864570531017098806655323885705096802876999897) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-795205857173016399699864570531017098806655323885705096802876999897 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (663282650726113252919509300551080773678486047838450643423299968668611 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH3)) = N3.frac (663282650726113252919509300551080773678486047838450643423299968668611) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (663282650726113252919509300551080773678486047838450643423299968668611 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (663282650726113252919509300551080773678486047838450643423299968668611 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH3)) = q11EdgeS003G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 2 3 q11EdgeS003G027082P08AtanH3 q11EdgeS003G027082P08AtanH2 q11EdgeS003G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1997763ff31bf84f : q11EdgeS003G027082P08AtanH1 = N3.frac (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanH1_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 1 5 = q11EdgeS003G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH1 = N3.frac (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1997763ff31bf84f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH2 = N3.frac (663282650726113252919509300551080773678486047838450643423299968668611) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6023e6e88feecbb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-158609438270839735921 : Int) * (663282650726113252919509300551080773678486047838450643423299968668611 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-105202888646462412933556621715638193035908001252719300299756949270505097883192177201875731 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH2) = N3.frac (-105202888646462412933556621715638193035908001252719300299756949270505097883192177201875731) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-105202888646462412933556621715638193035908001252719300299756949270505097883192177201875731 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH2)) = N3.frac (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH2)) = q11EdgeS003G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 1 4 q11EdgeS003G027082P08AtanH2 q11EdgeS003G027082P08AtanH1 q11EdgeS003G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7784fb85358c79d : q11EdgeS003G027082P08AtanH0 = N3.frac (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanH0_exact : hsum (-q11EdgeS003G027082P08AtanDown ^ 2) 0 6 = q11EdgeS003G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge8 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (-158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P08AtanH0 = N3.frac (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e7784fb85358c79d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P08AtanH1 = N3.frac (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1997763ff31bf84f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-158609438270839735921 : Int) * (20901730617302925351709789540006074092807359808427248284385441434696552055926217605314409709 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-3315211752098829266472846673556497373292268353510338490312504117022787088078427469440910736529969273761558456989 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH1) = N3.frac (-3315211752098829266472846673556497373292268353510338490312504117022787088078427469440910736529969273761558456989) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-3315211752098829266472846673556497373292268353510338490312504117022787088078427469440910736529969273761558456989 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH1)) = N3.frac (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P08AtanDown ^ 2)) * q11EdgeS003G027082P08AtanH1)) = q11EdgeS003G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P08AtanDown ^ 2) 0 5 q11EdgeS003G027082P08AtanH1 q11EdgeS003G027082P08AtanH0 q11EdgeS003G027082P08AtanH1_exact hBridge33
theorem q11EdgeS003G027082P08AtanP0_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c0fb09bbd203d52 : q11EdgeS003G027082P08AtanP1 = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP1_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP1 = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3c0fb09bbd203d52
  have hBridge2 : q11EdgeS003G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP0 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158609438270839735921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (158609438270839735921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP0 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 0 q11EdgeS003G027082P08AtanP0 q11EdgeS003G027082P08AtanP1 q11EdgeS003G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c026152eb96f076a : q11EdgeS003G027082P08AtanP2 = N3.frac (25156953908591320678350607349757017718241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP2_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP2 = N3.frac (25156953908591320678350607349757017718241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c026152eb96f076a
  have hBridge2 : q11EdgeS003G027082P08AtanP1 = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3c0fb09bbd203d52
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158609438270839735921 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (25156953908591320678350607349757017718241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP1 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (25156953908591320678350607349757017718241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25156953908591320678350607349757017718241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (25156953908591320678350607349757017718241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP1 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 1 q11EdgeS003G027082P08AtanP1 q11EdgeS003G027082P08AtanP2 q11EdgeS003G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a669c48a19f08b8b : q11EdgeS003G027082P08AtanP3 = N3.frac (3990130328047075497650610664340735093304399720882910424634961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP3_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP3 = N3.frac (3990130328047075497650610664340735093304399720882910424634961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a669c48a19f08b8b
  have hBridge2 : q11EdgeS003G027082P08AtanP2 = N3.frac (25156953908591320678350607349757017718241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c026152eb96f076a
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25156953908591320678350607349757017718241 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3990130328047075497650610664340735093304399720882910424634961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP2 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (3990130328047075497650610664340735093304399720882910424634961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3990130328047075497650610664340735093304399720882910424634961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3990130328047075497650610664340735093304399720882910424634961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP2 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 2 q11EdgeS003G027082P08AtanP2 q11EdgeS003G027082P08AtanP3 q11EdgeS003G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2157bba2a11ad06a : q11EdgeS003G027082P08AtanP4 = N3.frac (632872329958988126564576705267931681910319466890176201927046087731948810064134081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP4_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP4 = N3.frac (632872329958988126564576705267931681910319466890176201927046087731948810064134081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2157bba2a11ad06a
  have hBridge2 : q11EdgeS003G027082P08AtanP3 = N3.frac (3990130328047075497650610664340735093304399720882910424634961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a669c48a19f08b8b
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3990130328047075497650610664340735093304399720882910424634961 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (632872329958988126564576705267931681910319466890176201927046087731948810064134081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP3 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (632872329958988126564576705267931681910319466890176201927046087731948810064134081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (632872329958988126564576705267931681910319466890176201927046087731948810064134081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (632872329958988126564576705267931681910319466890176201927046087731948810064134081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP3 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 3 q11EdgeS003G027082P08AtanP3 q11EdgeS003G027082P08AtanP4 q11EdgeS003G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8333e6119d8ef33e : q11EdgeS003G027082P08AtanP5 = N3.frac (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP5_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP5 = N3.frac (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8333e6119d8ef33e
  have hBridge2 : q11EdgeS003G027082P08AtanP4 = N3.frac (632872329958988126564576705267931681910319466890176201927046087731948810064134081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2157bba2a11ad06a
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (632872329958988126564576705267931681910319466890176201927046087731948810064134081 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP4 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP4 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 4 q11EdgeS003G027082P08AtanP4 q11EdgeS003G027082P08AtanP5 q11EdgeS003G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8321895ec8762df8 : q11EdgeS003G027082P08AtanP6 = N3.frac (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanP6_exact : (q11EdgeS003G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P08AtanP6 = N3.frac (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8321895ec8762df8
  have hBridge2 : q11EdgeS003G027082P08AtanP5 = N3.frac (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8333e6119d8ef33e
  have hBridge3 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12594023911 : Int) * (12594023911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (158609438270839735921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P08AtanDown ^ 2) = (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanDown) := pow_two q11EdgeS003G027082P08AtanDown
  have hBridge10 : (q11EdgeS003G027082P08AtanDown ^ 2) = N3.frac (158609438270839735921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100379524751952644520880702889562763298105403322370752325904122614343029117958264096516739571576023601 : Int) * (158609438270839735921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P08AtanP5 * (q11EdgeS003G027082P08AtanDown ^ 2)) = N3.frac (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P08AtanP5 * (q11EdgeS003G027082P08AtanDown ^ 2)) = q11EdgeS003G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P08AtanDown ^ 2) 5 q11EdgeS003G027082P08AtanP5 q11EdgeS003G027082P08AtanP6 q11EdgeS003G027082P08AtanP5_exact hBridge19
def q11EdgeS003G027082P08AtanSeries : QI := ⟨((3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247 : Rat) / (6435 * 2 ^ 481)), ((3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS003G027082P08AtanShifted : QI := ⟨((1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639 : Rat) / (613689422607421875 * 2 ^ 481)), ((1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS003G027082P08AtanPositive : QI := ⟨((4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Rat) / (613689422607421875 * 2 ^ 481)), ((4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS003G027082P08AtanValue : QI := ⟨((1357280329757 : Rat) / 1099511627776), ((1357280329759 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d18d2c28291ed77 : q11EdgeS003G027082P08AtanSeries.lo = N3.frac (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d6239adfa791fb5 : q11EdgeS003G027082P08AtanSeries.hi = N3.frac (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanSeries_exact : atser q11EdgeS003G027082P08AtanRatio = q11EdgeS003G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P08AtanRatio q11EdgeS003G027082P08AtanDown q11EdgeS003G027082P08AtanUp q11EdgeS003G027082P08AtanH0 q11EdgeS003G027082P08AtanP6 q11EdgeS003G027082P08AtanSeries
    q11EdgeS003G027082P08AtanDown_exact q11EdgeS003G027082P08AtanUp_exact q11EdgeS003G027082P08AtanH0_exact q11EdgeS003G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08AtanDown = N3.frac (12594023911) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G027082P08AtanUp = N3.frac (100752191289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P08AtanH0 = N3.frac (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e7784fb85358c79d
  have hBridge7 : q11EdgeS003G027082P08AtanP6 = N3.frac (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8321895ec8762df8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12594023911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12594023911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (12594023911 : Int) * (1187114052604301757286147078227022655062893702037138837573799143533223323562014300353438837564741590919065642177891 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (14950542763582688152721054772253910804200788492307035930431171640768735559842897789975144471366400606570893163366929369551701 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) = N3.frac (14950542763582688152721054772253910804200788492307035930431171640768735559842897789975144471366400606570893163366929369551701) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12594023911 : Int) * (15921140034801062325765004821491443093393564924538456289502936321346007684050866109019127627640203279150927147870103471521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) = N3.frac (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat)) = N3.frac (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((14950542763582688152721054772253910804200788492307035930431171640768735559842897789975144471366400606570893163366929369551701 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) - ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat))) = N3.frac (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((14950542763582688152721054772253910804200788492307035930431171640768735559842897789975144471366400606570893163366929369551701 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (200511218288663951058885742088893521000094362793168229149028318335742000477326341117246426098861424602527384278095115842379581538631 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3671300986467613898720576777316270687538812547133409967892721349535636943576114752211097299829687256481726520890514799356050127826650475629857060937 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) + ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat))) = N3.frac (3671300986467613898720576777316270687538812547133409967892721349535636943576114752211097299829687256481726520890514799356050127826650475629857060937) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((100752191289 : Int) * 137438953472 - (12594023911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G027082P08AtanUp - q11EdgeS003G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((3671300986467613898720576777316270687538812547133409967892721349535636943576114752211097299829687256481726520890514799356050127826650475629857060937 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) + ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P08AtanUp - q11EdgeS003G027082P08AtanDown)) = N3.frac (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082P08AtanSeries.lo = N3.frac (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d18d2c28291ed77
  have hBridge52 : q11EdgeS003G027082P08AtanSeries.hi = N3.frac (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d6239adfa791fb5
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) - ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat))) = q11EdgeS003G027082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanH0) + ((q11EdgeS003G027082P08AtanDown * q11EdgeS003G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P08AtanUp - q11EdgeS003G027082P08AtanDown)) = q11EdgeS003G027082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1f941f145f0ff8bf : q11EdgeS003G027082P08AtanShifted.lo = N3.frac (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc94e36c317fd431 : q11EdgeS003G027082P08AtanShifted.hi = N3.frac (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanShifted_exact : atanS q11EdgeS003G027082P08AtanReduced = q11EdgeS003G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P08AtanReduced q11EdgeS003G027082P08AtanRatio q11EdgeS003G027082P08AtanIndex q11EdgeS003G027082P08AtanSeries q11EdgeS003G027082P08AtanShifted
    q11EdgeS003G027082P08AtanIndex_exact q11EdgeS003G027082P08AtanRatio_exact q11EdgeS003G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P08AtanSeries.lo = N3.frac (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d18d2c28291ed77
  have hBridge9 : q11EdgeS003G027082P08AtanSeries.hi = N3.frac (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d6239adfa791fb5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3671300986467415392614471000004722390654144542547619874473556112988779405540962367630624746751981182519888648080158297245614813661966519844133816247 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P08AtanSeries.lo) = N3.frac (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3671300986504154579899031701852871458661932150090954359736650191081819673511485172672110703240656314382844243893510946438365150131355906578920618057 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P08AtanSeries.hi) = N3.frac (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P08AtanShifted.lo = N3.frac (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1f941f145f0ff8bf
  have hBridge21 : q11EdgeS003G027082P08AtanShifted.hi = N3.frac (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc94e36c317fd431
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P08AtanSeries.lo) = q11EdgeS003G027082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P08AtanSeries.hi) = q11EdgeS003G027082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_507d6809b89848df : q11EdgeS003G027082P08AtanPositive.lo = N3.frac (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e06eec3e81cb48a1 : q11EdgeS003G027082P08AtanPositive.hi = N3.frac (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P08AtanPositive_exact : atanP q11EdgeS003G027082P08AtanMagnitude = q11EdgeS003G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P08AtanMagnitude q11EdgeS003G027082P08AtanReduced q11EdgeS003G027082P08AtanShifted q11EdgeS003G027082P08AtanPositive
    q11EdgeS003G027082P08AtanReduced_exact q11EdgeS003G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08AtanMagnitude = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (139470462951852479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90705542701852478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P08AtanShifted.lo = N3.frac (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1f941f145f0ff8bf
  have hBridge24 : q11EdgeS003G027082P08AtanShifted.hi = N3.frac (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc94e36c317fd431
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1288774984210276180206161838091620728075359307327397863245608740906689189906741957784922181524458366009797945230172860002880849232526750227170722014242674848517113 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P08AtanShifted.hi) = N3.frac (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1288774984206772458266606239877158189542763680473625643971749431301545011001861672027643450650788179115872061469128650281277047345352678609270290123374976134853639 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P08AtanShifted.lo) = N3.frac (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P08AtanPositive.lo = N3.frac (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_507d6809b89848df
  have hBridge46 : q11EdgeS003G027082P08AtanPositive.hi = N3.frac (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e06eec3e81cb48a1
  have hInt47 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P08AtanShifted.hi) = q11EdgeS003G027082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P08AtanShifted.lo) = q11EdgeS003G027082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P08AtanValue_exact : atanI q11EdgeS003G027082P08AtanArgument = q11EdgeS003G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P08AtanArgument q11EdgeS003G027082P08AtanMagnitude q11EdgeS003G027082P08AtanPositive q11EdgeS003G027082P08AtanValue
    q11EdgeS003G027082P08AtanMagnitude_exact q11EdgeS003G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08AtanArgument = N3.frac (139470462951852479) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (139470462951852479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139470462951852479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P08AtanPositive.lo = N3.frac (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_507d6809b89848df
  have hBridge10 : q11EdgeS003G027082P08AtanPositive.hi = N3.frac (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e06eec3e81cb48a1
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1357280329757 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2545882866073205896594055424785757786239289202895455363108506391881408052707219300225836274938818889786300084276157467822528894534930309066039162418346217619587072 rfl
  have hInt13 : (4729838161417291905385739568460969483670298047360447478931567156770135186514971899893931790572248571905237668153533376657064663283204039614381084583292998252016647 : Int) * 1099511627776 < ((1357280329757 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1285685264664749198495013593333868292841717619318497532204503830589689347825539749280192810833422861772668708022398214995351301749596538000072837581653782380412927 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P08AtanPositive.lo) = N3.frac (1357280329757) 1099511627776 := root129_rdn_cert (1357280329757 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1357280329759 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2566697769434779038153804227148347522614073264924644263646246060611174669270647453636421760943010083549608591743677603682481936454022275694064668435782922672275455 rfl
  have hInt17 : (4729838161420795627344453007329121797678339019304817828600831500486349129896417236763566008448582554046693697343438795136463309131870889646370917455583331201010681 : Int) * 1099511627776 ≤ (1357280329759 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1264870361303176056935264790971278556466933557289308631666764161859922731262111595869607324829231668009360200554878079135398259830504571372047331564217077327724544 rfl
  have hBridge18 : (rup q11EdgeS003G027082P08AtanPositive.hi) = N3.frac (1357280329759) 1099511627776 := root129_rup_cert (1357280329759 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P08AtanValue.lo = N3.frac (1357280329757) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082P08AtanValue.hi = N3.frac (1357280329759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1357280329757 : Int) * 1099511627776 = (1357280329757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P08AtanPositive.lo) = q11EdgeS003G027082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1357280329759 : Int) * 1099511627776 = (1357280329759 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P08AtanPositive.hi) = q11EdgeS003G027082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P08 : EV := ⟨⟨((-256195678909 : Rat) / 549755813888), ((-64048919725 : Rat) / 137438953472)⟩, ⟨((152390655867 : Rat) / 1099511627776), ((76195327941 : Rat) / 549755813888)⟩, ⟨((1357280329757 : Rat) / 1099511627776), ((1357280329759 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082P08AtU_exact : edge q11EdgeS003G027082P08U q11EdgeS003G027082Y = q11EdgeS003G027082P08 := by
  refine q11Edge082_exact q11EdgeS003G027082P08U q11EdgeS003G027082Y q11EdgeS003G027082P08LogArgument q11EdgeS003G027082P08AtanArgument q11EdgeS003G027082P08LogValue q11EdgeS003G027082P08AtanValue q11EdgeS003G027082P08
    q11EdgeS003G027082P08LogArgument_exact q11EdgeS003G027082P08AtanArgument_exact q11EdgeS003G027082P08LogValue_exact q11EdgeS003G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P08U = N3.frac (139470462951852479) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (139470462951852479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139470462951852479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P08LogValue.lo = N3.frac (152390655867) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G027082P08LogValue.hi = N3.frac (76195327941) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (152390655867 : Int) * (1099511627776 : Int) = (152390655867 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) = N3.frac (152390655867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (76195327941 : Int) * (549755813888 : Int) = (76195327941 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) = N3.frac (76195327941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P08AtanValue.lo = N3.frac (1357280329757) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082P08AtanValue.hi = N3.frac (1357280329759) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((152390655867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-947120971909 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-947120971909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139470462951852479 : Int) * (-947120971909 : Int) * (141427676545958847950356480000 : Int) = (-132095400423556696982471012411 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (-132095400423556696982471012411) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1357280329757 : Int) * (1767845956824485599379456 : Int) = (827345837968672585990625 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.lo) = N3.frac (827345837968672585990625) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-132095400423556696982471012411 : Int) * 1767845956824485599379456 + (827345837968672585990625 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (-65907733386062890103221012411 : Int) * 141427676545958847950356480000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.lo)) = N3.frac (-65907733386062890103221012411) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((76195327941 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-473560485947 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-473560485947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139470462951852479 : Int) * (-473560485947 : Int) * (70713838272979423975178240000 : Int) = (-66047700210732320019096612613 : Int) * 128627722502605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (-66047700210732320019096612613) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1357280329759 : Int) * (1767845956824485599379456 : Int) = (827345837969891708996875 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.hi) = N3.frac (827345837969891708996875) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66047700210732320019096612613 : Int) * 1767845956824485599379456 + (827345837969891708996875 : Int) * 70713838272979423975178240000) * (70713838272979423975178240000 : Int) = (-32953866691936651659221612613 : Int) * 70713838272979423975178240000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.hi)) = N3.frac (-32953866691936651659221612613) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-512391357818 : Int) * 141427676545958847950356480000 ≤ (-65907733386062890103221012411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92137852734627027629652312064 rfl
  have hInt80 : (-65907733386062890103221012411 : Int) * 1099511627776 < ((-512391357818 : Int)+1) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49289823811331820320704167935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.lo))) = N3.frac (-512391357818) 1099511627776 := root129_rdn_cert (-512391357818 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70713838272979423975178240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-512391357800 : Int)-1) * 70713838272979423975178240000 < (-32953866691936651659221612613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47671740670584789350127501311 rfl
  have hInt84 : (-32953866691936651659221612613 : Int) * 1099511627776 ≤ (-512391357800 : Int) * 70713838272979423975178240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23042097602394634625050738688 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.hi))) = N3.frac (-512391357800) 1099511627776 := root129_rup_cert (-512391357800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P08.g.lo = N3.frac (-256195678909) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-512391357818 : Int) * 549755813888 = (-256195678909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.lo))) = q11EdgeS003G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P08.g.hi = N3.frac (-64048919725) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-512391357800 : Int) * 137438953472 = (-64048919725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P08AtanValue.hi))) = q11EdgeS003G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P08.l.lo = N3.frac (152390655867) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (152390655867 : Int) * 1099511627776 = (152390655867 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.lo) = q11EdgeS003G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P08.l.hi = N3.frac (76195327941) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (76195327941 : Int) * 549755813888 = (76195327941 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P08LogValue.hi) = q11EdgeS003G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P08.a.lo = N3.frac (1357280329757) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1357280329757 : Int) * 1099511627776 = (1357280329757 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082P08AtanValue.lo = q11EdgeS003G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P08.a.hi = N3.frac (1357280329759) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1357280329759 : Int) * 1099511627776 = (1357280329759 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082P08AtanValue.hi = q11EdgeS003G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P08_exact : edge (q11EdgeS003G027082X - pinnedEdge 8) q11EdgeS003G027082Y = q11EdgeS003G027082P08 := by
  rw [q11EdgeS003G027082P08U_exact]
  exact q11EdgeS003G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
