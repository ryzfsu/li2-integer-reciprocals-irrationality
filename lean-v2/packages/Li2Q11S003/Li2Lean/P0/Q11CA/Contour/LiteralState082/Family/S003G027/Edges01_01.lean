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
def q11EdgeS003G027082P01U : Rat := ((126009860070815927 : Rat) / 64313861251302500)
def q11EdgeS003G027082P01LogArgument : Rat := ((16472989196813825114720335516869329 : Rat) / 4136272749051789171057946506250000)
def q11EdgeS003G027082P01AtanArgument : Rat := ((126009860070815927 : Rat) / 24382460125000000)
theorem q11EdgeS003G027082P01U_exact : q11EdgeS003G027082X - pinnedEdge 1 = q11EdgeS003G027082P01U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (12 : Int) * 128627722502605000) * (64313861251302500 : Int) = (126009860070815927 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 1) = N3.frac (126009860070815927) (64313861251302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P01U = N3.frac (126009860070815927) (64313861251302500) := rfl
  have hInt9 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126009860070815927 : Int) * 64313861251302500 = (126009860070815927 : Int) * 64313861251302500 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 1) = q11EdgeS003G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P01LogArgument_exact : q11EdgeS003G027082P01U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P01LogArgument := by
  have hBridge1 : q11EdgeS003G027082P01U = N3.frac (126009860070815927) (64313861251302500) := rfl
  have hInt2 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126009860070815927 : Int) * (126009860070815927 : Int) * (4136272749051789171057946506250000 : Int) = (15878484835066610099095335516869329 : Int) * 64313861251302500 * 64313861251302500 := rfl
  have hBridge6 : (q11EdgeS003G027082P01U * q11EdgeS003G027082P01U) = N3.frac (15878484835066610099095335516869329) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01U ^ 2) = (q11EdgeS003G027082P01U * q11EdgeS003G027082P01U) := pow_two q11EdgeS003G027082P01U
  have hBridge8 : (q11EdgeS003G027082P01U ^ 2) = N3.frac (15878484835066610099095335516869329) (4136272749051789171057946506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15878484835066610099095335516869329 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 4136272749051789171057946506250000) * (4136272749051789171057946506250000 : Int) = (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P01U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P01LogArgument = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := rfl
  have hInt23 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 = (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P01U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P01AtanArgument_exact : q11EdgeS003G027082P01U / q11EdgeS003G027082Y = q11EdgeS003G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P01U = N3.frac (126009860070815927) (64313861251302500) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126009860070815927 : Int) * 25725544500521 * (24382460125000000 : Int) = (126009860070815927 : Int) * 64313861251302500 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P01U / q11EdgeS003G027082Y) = N3.frac (126009860070815927) (24382460125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P01AtanArgument = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hInt10 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126009860070815927 : Int) * 24382460125000000 = (126009860070815927 : Int) * 24382460125000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P01U / q11EdgeS003G027082Y) = q11EdgeS003G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P01LogK : Int := 2
def q11EdgeS003G027082P01LogDown : Rat := ((68420004347 : Rat) / 68719476736)
def q11EdgeS003G027082P01LogUp : Rat := ((1094720069553 : Rat) / 1099511627776)
def q11EdgeS003G027082P01LogY : Rat := ((-299472389 : Rat) / 137139481083)
theorem q11EdgeS003G027082P01LogK_exact : logRed q11EdgeS003G027082P01LogArgument = q11EdgeS003G027082P01LogK := by
  have hBridge1 : q11EdgeS003G027082P01LogArgument = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := rfl
  have hInt2 : (4136272749051789171057946506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (531577588614916882596527829484769 : Int) * 16472989196813825114720335516869329 + (-2117044113333501461454337477537035 : Int) * 4136272749051789171057946506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P01LogArgument.num = (16472989196813825114720335516869329 : Int) ∧ q11EdgeS003G027082P01LogArgument.den = (4136272749051789171057946506250000 : Nat) := N3.canonical hInt2 (531577588614916882596527829484769) (-2117044113333501461454337477537035) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 16472989196813825114720335516869329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16472989196813825114720335516869329 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16472989196813825114720335516869329 = 113 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 111 ≤ 4136272749051789171057946506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4136272749051789171057946506250000 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4136272749051789171057946506250000 = 111 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16472989196813825114720335516869329 : Int) * 1 * (16545090996207156684231786025000000 : Int) = (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P01LogArgument / pow2z (2 : Int)) = N3.frac (16472989196813825114720335516869329) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16472989196813825114720335516869329 : Int) * 3 ≤ (4 : Int) * 16545090996207156684231786025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16761396394387151392766137549392013 rfl
  have hBridge42 : (q11EdgeS003G027082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt45 : (2 : Int) * 16545090996207156684231786025000000 ≤ (16472989196813825114720335516869329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16328785598027161975697434500607987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (113 : Int) - 111 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16472989196813825114720335516869329 : Int) - (Nat.log2 4136272749051789171057946506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G027082P01LogDown_exact : rdn (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK) = q11EdgeS003G027082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogArgument = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := rfl
  have hInt10 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16472989196813825114720335516869329 : Int) * 1 * (16545090996207156684231786025000000 : Int) = (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK) = N3.frac (16472989196813825114720335516869329) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16545090996207156684231786025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1094720069552 : Int) * 16545090996207156684231786025000000 ≤ (16472989196813825114720335516869329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13164151144763544184680625478882304 rfl
  have hInt18 : (16472989196813825114720335516869329 : Int) * 1099511627776 < ((1094720069552 : Int)+1) * 16545090996207156684231786025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3380939851443612499551160546117695 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK)) = N3.frac (1094720069552) 1099511627776 := root129_rdn_cert (1094720069552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P01LogDown = N3.frac (68420004347) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094720069552 : Int) * 68719476736 = (68420004347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK)) = q11EdgeS003G027082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P01LogUp_exact : rup (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK) = q11EdgeS003G027082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogArgument = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := rfl
  have hInt10 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16472989196813825114720335516869329 : Int) * 1 * (16545090996207156684231786025000000 : Int) = (16472989196813825114720335516869329 : Int) * 4136272749051789171057946506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK) = N3.frac (16472989196813825114720335516869329) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16545090996207156684231786025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1094720069553 : Int)-1) * 16545090996207156684231786025000000 < (16472989196813825114720335516869329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13164151144763544184680625478882303 rfl
  have hInt18 : (16472989196813825114720335516869329 : Int) * 1099511627776 ≤ (1094720069553 : Int) * 16545090996207156684231786025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3380939851443612499551160546117696 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK)) = N3.frac (1094720069553) 1099511627776 := root129_rup_cert (1094720069553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P01LogUp = N3.frac (1094720069553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094720069553 : Int) * 1099511627776 = (1094720069553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P01LogArgument / pow2z q11EdgeS003G027082P01LogK)) = q11EdgeS003G027082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P01LogY_exact : logCoordinate q11EdgeS003G027082P01LogDown = q11EdgeS003G027082P01LogY := by
  have hBridge1 : q11EdgeS003G027082P01LogDown = N3.frac (68420004347) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((68420004347 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-299472389 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P01LogDown - (1 : Rat)) = N3.frac (-299472389) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((68420004347 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (137139481083 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P01LogDown + (1 : Rat)) = N3.frac (137139481083) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-299472389 : Int) * 68719476736 * (137139481083 : Int) = (-299472389 : Int) * 68719476736 * (137139481083 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P01LogDown - (1 : Rat)) / (q11EdgeS003G027082P01LogDown + (1 : Rat))) = N3.frac (-299472389) (137139481083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P01LogDown = ((q11EdgeS003G027082P01LogDown - (1 : Rat)) / (q11EdgeS003G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P01LogDown = N3.frac (-299472389) (137139481083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt23 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-299472389 : Int) * 137139481083 = (-299472389 : Int) * 137139481083 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P01LogDown = q11EdgeS003G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P01LogH0 : Rat := ((301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556 : Rat) / 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955)
def q11EdgeS003G027082P01LogH1 : Rat := ((5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681 : Rat) / 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595)
def q11EdgeS003G027082P01LogH2 : Rat := ((170744200223043263733948685747564329772954891761363593368963746680096 : Rat) / 853718093234205480815137586423099253031729224634384327186043177492355)
def q11EdgeS003G027082P01LogH3 : Rat := ((1296949447492152332481609408431256505905417325 : Rat) / 9078612460727235790091540559588816058998922239)
def q11EdgeS003G027082P01LogH4 : Rat := ((7662237671935763840284 : Rat) / 68959869996286554460593)
def q11EdgeS003G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P01LogP1 : Rat := ((89683711773367321 : Rat) / 18807237271714514852889)
def q11EdgeS003G027082P01LogP2 : Rat := ((8043168157448424224913475190717041 : Rat) / 353712173794567628185384697126836989311646321)
def q11EdgeS003G027082P01LogP3 : Rat := ((721341174777330385870933147502772752863953067217161 : Rat) / 6652348778448354395962111063037137036610877075073124627423713071369)
def q11EdgeS003G027082P01LogP4 : Rat := ((64692554008992279542504023753858863320842393152057902427939727795681 : Rat) / 125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041)
def q11EdgeS003G027082P01LogP5 : Rat := ((5801868367625462182303312222147655915097122002542585031849310510621664687006050340601 : Rat) / 2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449)
def q11EdgeS003G027082P01LogP6 : Rat := ((520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921 : Rat) / 44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161)
theorem q11EdgeS003G027082P01LogH6_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 6 0 = q11EdgeS003G027082P01LogH6 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P01LogH5_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 5 1 = q11EdgeS003G027082P01LogH5 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18807237271714514852889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH6)) = q11EdgeS003G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 5 0 q11EdgeS003G027082P01LogH6 q11EdgeS003G027082P01LogH5 q11EdgeS003G027082P01LogH6_exact hBridge32
theorem q11EdgeS003G027082P01LogH4_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 4 2 = q11EdgeS003G027082P01LogH4 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH4 = N3.frac (7662237671935763840284) (68959869996286554460593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206879609988859663381779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (1 : Int) * (206879609988859663381779 : Int) = (89683711773367321 : Int) * 18807237271714514852889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH5) = N3.frac (89683711773367321) (206879609988859663381779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206879609988859663381779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68959869996286554460593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206879609988859663381779 + (89683711773367321 : Int) * 9) * (68959869996286554460593 : Int) = (7662237671935763840284 : Int) * 9 * 206879609988859663381779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH5)) = N3.frac (7662237671935763840284) (68959869996286554460593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68959869996286554460593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68959869996286554460593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7662237671935763840284 : Int) * 68959869996286554460593 = (7662237671935763840284 : Int) * 68959869996286554460593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH5)) = q11EdgeS003G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 4 1 q11EdgeS003G027082P01LogH5 q11EdgeS003G027082P01LogH4 q11EdgeS003G027082P01LogH5_exact hBridge32
theorem q11EdgeS003G027082P01LogH3_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 3 3 = q11EdgeS003G027082P01LogH3 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH3 = N3.frac (1296949447492152332481609408431256505905417325) (9078612460727235790091540559588816058998922239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH4 = N3.frac (7662237671935763840284) (68959869996286554460593) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68959869996286554460593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1296944637246747970013077222798402294142703177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (7662237671935763840284 : Int) * (1296944637246747970013077222798402294142703177 : Int) = (687177914908924076026518979173108959164 : Int) * 18807237271714514852889 * 68959869996286554460593 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH4) = N3.frac (687177914908924076026518979173108959164) (1296944637246747970013077222798402294142703177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1296944637246747970013077222798402294142703177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9078612460727235790091540559588816058998922239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1296944637246747970013077222798402294142703177 + (687177914908924076026518979173108959164 : Int) * 7) * (9078612460727235790091540559588816058998922239 : Int) = (1296949447492152332481609408431256505905417325 : Int) * 7 * 1296944637246747970013077222798402294142703177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH4)) = N3.frac (1296949447492152332481609408431256505905417325) (9078612460727235790091540559588816058998922239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9078612460727235790091540559588816058998922239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9078612460727235790091540559588816058998922239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1296949447492152332481609408431256505905417325 : Int) * 9078612460727235790091540559588816058998922239 = (1296949447492152332481609408431256505905417325 : Int) * 9078612460727235790091540559588816058998922239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH4)) = q11EdgeS003G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 3 2 q11EdgeS003G027082P01LogH4 q11EdgeS003G027082P01LogH3 q11EdgeS003G027082P01LogH4_exact hBridge32
theorem q11EdgeS003G027082P01LogH2_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 2 4 = q11EdgeS003G027082P01LogH2 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH2 = N3.frac (170744200223043263733948685747564329772954891761363593368963746680096) (853718093234205480815137586423099253031729224634384327186043177492355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH3 = N3.frac (1296949447492152332481609408431256505905417325) (9078612460727235790091540559588816058998922239) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9078612460727235790091540559588816058998922239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170743618646841096163027517284619850606345844926876865437208635498471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (1296949447492152332481609408431256505905417325 : Int) * (170743618646841096163027517284619850606345844926876865437208635498471 : Int) = (116315240433514184233692588895833321809366897345586351022236325 : Int) * 18807237271714514852889 * 9078612460727235790091540559588816058998922239 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH3) = N3.frac (116315240433514184233692588895833321809366897345586351022236325) (170743618646841096163027517284619850606345844926876865437208635498471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170743618646841096163027517284619850606345844926876865437208635498471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (853718093234205480815137586423099253031729224634384327186043177492355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170743618646841096163027517284619850606345844926876865437208635498471 + (116315240433514184233692588895833321809366897345586351022236325 : Int) * 5) * (853718093234205480815137586423099253031729224634384327186043177492355 : Int) = (170744200223043263733948685747564329772954891761363593368963746680096 : Int) * 5 * 170743618646841096163027517284619850606345844926876865437208635498471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH3)) = N3.frac (170744200223043263733948685747564329772954891761363593368963746680096) (853718093234205480815137586423099253031729224634384327186043177492355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853718093234205480815137586423099253031729224634384327186043177492355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (853718093234205480815137586423099253031729224634384327186043177492355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170744200223043263733948685747564329772954891761363593368963746680096 : Int) * 853718093234205480815137586423099253031729224634384327186043177492355 = (170744200223043263733948685747564329772954891761363593368963746680096 : Int) * 853718093234205480815137586423099253031729224634384327186043177492355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH3)) = q11EdgeS003G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 2 3 q11EdgeS003G027082P01LogH3 q11EdgeS003G027082P01LogH2 q11EdgeS003G027082P01LogH3_exact hBridge32
theorem q11EdgeS003G027082P01LogH1_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 1 5 = q11EdgeS003G027082P01LogH1 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH1 = N3.frac (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681) (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH2 = N3.frac (170744200223043263733948685747564329772954891761363593368963746680096) (853718093234205480815137586423099253031729224634384327186043177492355) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (853718093234205480815137586423099253031729224634384327186043177492355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (170744200223043263733948685747564329772954891761363593368963746680096 : Int) * (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) = (15312973639777532307994806162434730153331090120433076368954394537423796432364487542816 : Int) * 18807237271714514852889 * 853718093234205480815137586423099253031729224634384327186043177492355 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH2) = N3.frac (15312973639777532307994806162434730153331090120433076368954394537423796432364487542816) (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 + (15312973639777532307994806162434730153331090120433076368954394537423796432364487542816 : Int) * 3) * (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) = (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681 : Int) * 3 * 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH2)) = N3.frac (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681) (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681 : Int) * 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 = (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681 : Int) * 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH2)) = q11EdgeS003G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 1 4 q11EdgeS003G027082P01LogH2 q11EdgeS003G027082P01LogH1 q11EdgeS003G027082P01LogH2_exact hBridge32
theorem q11EdgeS003G027082P01LogH0_exact : hsum (q11EdgeS003G027082P01LogY ^ 2) 0 6 = q11EdgeS003G027082P01LogH0 := by
  have hBridge1 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt2 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge6 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge8 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P01LogH0 = N3.frac (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556) (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P01LogH1 = N3.frac (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681) (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595) := rfl
  have hInt19 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89683711773367321 : Int) * (5352041560510771947083923658711802898502817632961832453269878604761174143084151414069930681 : Int) * (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) = (479990952711931127222056994512219765544754347975412039524730457430668072428398775951149853642461188420675601 : Int) * 18807237271714514852889 * 16056078742611396508654846991716921391317992905615136060580528951099910157863157148747163595 := rfl
  have hBridge23 : ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH1) = N3.frac (479990952711931127222056994512219765544754347975412039524730457430668072428398775951149853642461188420675601) (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 + (479990952711931127222056994512219765544754347975412039524730457430668072428398775951149853642461188420675601 : Int) * 1) * (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) = (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556 : Int) * 1 * 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH1)) = N3.frac (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556) (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556 : Int) * 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 = (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556 : Int) * 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P01LogY ^ 2) * q11EdgeS003G027082P01LogH1)) = q11EdgeS003G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 0 5 q11EdgeS003G027082P01LogH1 q11EdgeS003G027082P01LogH0 q11EdgeS003G027082P01LogH1_exact hBridge32
theorem q11EdgeS003G027082P01LogP0_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P01LogP0 := by
  have hBridge1 : q11EdgeS003G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P01LogP1_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P01LogP1 := by
  have hBridge1 : q11EdgeS003G027082P01LogP1 = N3.frac (89683711773367321) (18807237271714514852889) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (89683711773367321 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 1 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP0 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89683711773367321 : Int) * 18807237271714514852889 = (89683711773367321 : Int) * 18807237271714514852889 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP0 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 0 q11EdgeS003G027082P01LogP0 q11EdgeS003G027082P01LogP1 q11EdgeS003G027082P01LogP0_exact hBridge19
theorem q11EdgeS003G027082P01LogP2_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P01LogP2 := by
  have hBridge1 : q11EdgeS003G027082P01LogP2 = N3.frac (8043168157448424224913475190717041) (353712173794567628185384697126836989311646321) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP1 = N3.frac (89683711773367321) (18807237271714514852889) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353712173794567628185384697126836989311646321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89683711773367321 : Int) * (89683711773367321 : Int) * (353712173794567628185384697126836989311646321 : Int) = (8043168157448424224913475190717041 : Int) * 18807237271714514852889 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP1 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (8043168157448424224913475190717041) (353712173794567628185384697126836989311646321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353712173794567628185384697126836989311646321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353712173794567628185384697126836989311646321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8043168157448424224913475190717041 : Int) * 353712173794567628185384697126836989311646321 = (8043168157448424224913475190717041 : Int) * 353712173794567628185384697126836989311646321 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP1 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 1 q11EdgeS003G027082P01LogP1 q11EdgeS003G027082P01LogP2 q11EdgeS003G027082P01LogP1_exact hBridge19
theorem q11EdgeS003G027082P01LogP3_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P01LogP3 := by
  have hBridge1 : q11EdgeS003G027082P01LogP3 = N3.frac (721341174777330385870933147502772752863953067217161) (6652348778448354395962111063037137036610877075073124627423713071369) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP2 = N3.frac (8043168157448424224913475190717041) (353712173794567628185384697126836989311646321) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (353712173794567628185384697126836989311646321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6652348778448354395962111063037137036610877075073124627423713071369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8043168157448424224913475190717041 : Int) * (89683711773367321 : Int) * (6652348778448354395962111063037137036610877075073124627423713071369 : Int) = (721341174777330385870933147502772752863953067217161 : Int) * 353712173794567628185384697126836989311646321 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP2 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (721341174777330385870933147502772752863953067217161) (6652348778448354395962111063037137036610877075073124627423713071369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6652348778448354395962111063037137036610877075073124627423713071369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6652348778448354395962111063037137036610877075073124627423713071369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721341174777330385870933147502772752863953067217161 : Int) * 6652348778448354395962111063037137036610877075073124627423713071369 = (721341174777330385870933147502772752863953067217161 : Int) * 6652348778448354395962111063037137036610877075073124627423713071369 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP2 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 2 q11EdgeS003G027082P01LogP2 q11EdgeS003G027082P01LogP3 q11EdgeS003G027082P01LogP2_exact hBridge19
theorem q11EdgeS003G027082P01LogP4_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P01LogP4 := by
  have hBridge1 : q11EdgeS003G027082P01LogP4 = N3.frac (64692554008992279542504023753858863320842393152057902427939727795681) (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP3 = N3.frac (721341174777330385870933147502772752863953067217161) (6652348778448354395962111063037137036610877075073124627423713071369) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (6652348778448354395962111063037137036610877075073124627423713071369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721341174777330385870933147502772752863953067217161 : Int) * (89683711773367321 : Int) * (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 : Int) = (64692554008992279542504023753858863320842393152057902427939727795681 : Int) * 6652348778448354395962111063037137036610877075073124627423713071369 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP3 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (64692554008992279542504023753858863320842393152057902427939727795681) (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64692554008992279542504023753858863320842393152057902427939727795681 : Int) * 125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 = (64692554008992279542504023753858863320842393152057902427939727795681 : Int) * 125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP3 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 3 q11EdgeS003G027082P01LogP3 q11EdgeS003G027082P01LogP4 q11EdgeS003G027082P01LogP3_exact hBridge19
theorem q11EdgeS003G027082P01LogP5_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P01LogP5 := by
  have hBridge1 : q11EdgeS003G027082P01LogP5 = N3.frac (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601) (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP4 = N3.frac (64692554008992279542504023753858863320842393152057902427939727795681) (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64692554008992279542504023753858863320842393152057902427939727795681 : Int) * (89683711773367321 : Int) * (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 : Int) = (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601 : Int) * 125112301890478414353154651883508478373906438225572488783744381437142157074258367392835041 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP4 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601) (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601 : Int) * 2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 = (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601 : Int) * 2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP4 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 4 q11EdgeS003G027082P01LogP4 q11EdgeS003G027082P01LogP5 q11EdgeS003G027082P01LogP4_exact hBridge19
theorem q11EdgeS003G027082P01LogP6_exact : (q11EdgeS003G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P01LogP6 := by
  have hBridge1 : q11EdgeS003G027082P01LogP6 = N3.frac (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921) (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161) := rfl
  have hBridge2 : q11EdgeS003G027082P01LogP5 = N3.frac (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601) (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449) := rfl
  have hBridge3 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hInt4 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge8 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge10 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge9.trans hBridge8
  have hInt11 : (2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5801868367625462182303312222147655915097122002542585031849310510621664687006050340601 : Int) * (89683711773367321 : Int) * (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 : Int) = (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921 : Int) * 2353016747264603992423510866151925286901841706053362013010861682522583239489468212676632129476481954792759283449 * 18807237271714514852889 := rfl
  have hBridge15 : (q11EdgeS003G027082P01LogP5 * (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921) (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921 : Int) * 44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 = (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921 : Int) * 44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 := rfl
  have hBridge19 : (q11EdgeS003G027082P01LogP5 * (q11EdgeS003G027082P01LogY ^ 2)) = q11EdgeS003G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01LogY ^ 2) 5 q11EdgeS003G027082P01LogP5 q11EdgeS003G027082P01LogP6 q11EdgeS003G027082P01LogP5_exact hBridge19
def q11EdgeS003G027082P01LogPositive : QI := ⟨((1519444740357 : Rat) / 1099511627776), ((1519444740359 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P01LogPositive_exact : logPos q11EdgeS003G027082P01LogArgument q11EdgeS003G027082P01LogK = q11EdgeS003G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P01LogArgument q11EdgeS003G027082P01LogK q11EdgeS003G027082P01LogDown q11EdgeS003G027082P01LogUp q11EdgeS003G027082P01LogY q11EdgeS003G027082P01LogH0 q11EdgeS003G027082P01LogP6 q11EdgeS003G027082P01LogPositive
    q11EdgeS003G027082P01LogDown_exact q11EdgeS003G027082P01LogUp_exact q11EdgeS003G027082P01LogY_exact q11EdgeS003G027082P01LogH0_exact q11EdgeS003G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01LogDown = N3.frac (68420004347) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G027082P01LogUp = N3.frac (1094720069553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P01LogY = N3.frac (-299472389) (137139481083) := rfl
  have hBridge7 : q11EdgeS003G027082P01LogH0 = N3.frac (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556) (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955) := rfl
  have hBridge8 : q11EdgeS003G027082P01LogP6 = N3.frac (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921) (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (68420004347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68420004346 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (137139481083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137139481082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-299472389 : Int) * 1 < (0 : Int) * 137139481083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299472388 rfl
  have hBridge16 : q11EdgeS003G027082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082P01LogY) = N3.frac (299472389) (137139481083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-299472389) (137139481083))
  have hInt18 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-299472389 : Int) * (301970962556576890958811116546491590705501897031196100415100107320855613069220849025610407766002159992925862051556 : Int) * (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) = (-90431965565447629197627665671935266236986848547964303718793920813533019969899190026307870996948819832241731008463916487284 : Int) * 137139481083 * 301970482565624179027683894489497078485736352276848125003060582590398182401148420626834456616148517531737441375955 := rfl
  have hBridge22 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0) = N3.frac (-90431965565447629197627665671935266236986848547964303718793920813533019969899190026307870996948819832241731008463916487284) (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90431965565447629197627665671935266236986848547964303718793920813533019969899190026307870996948819832241731008463916487284 : Int) * (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) = (-180863931130895258395255331343870532473973697095928607437587841627066039939798380052615741993897639664483462016927832974568 : Int) * 1 * 41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) = N3.frac (-180863931130895258395255331343870532473973697095928607437587841627066039939798380052615741993897639664483462016927832974568) (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6068935525184495714321739340054145505138041030511703361096102763885297779582278972203349242122317627631473637700839050708369011545437566175776363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299472389 : Int) * (520333090429139102864266386988584355085900348096235159105813533879856751424974937548084313012732899921 : Int) * (6068935525184495714321739340054145505138041030511703361096102763885297779582278972203349242122317627631473637700839050708369011545437566175776363 : Int) = (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 137139481083 * 44253744270123312920379976993369308541341121318523804911137347502874813539972996167205784891691674709058178781127297775574951287534161 := rfl
  have hBridge32 : ((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) = N3.frac (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269) (6068935525184495714321739340054145505138041030511703361096102763885297779582278972203349242122317627631473637700839050708369011545437566175776363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (137139481083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-299472389 : Int) * (-299472389 : Int) * (18807237271714514852889 : Int) = (89683711773367321 : Int) * 137139481083 * 137139481083 := rfl
  have hBridge37 : (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) = N3.frac (89683711773367321) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082P01LogY ^ 2) = (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogY) := pow_two q11EdgeS003G027082P01LogY
  have hBridge39 : (q11EdgeS003G027082P01LogY ^ 2) = N3.frac (89683711773367321) (18807237271714514852889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18807237271714514852889 - (89683711773367321 : Int) * 1) * (18807237271714514852889 : Int) = (18807147588002741485568 : Int) * 1 * 18807237271714514852889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2)) = N3.frac (18807147588002741485568) (18807237271714514852889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6068935525184495714321739340054145505138041030511703361096102763885297779582278972203349242122317627631473637700839050708369011545437566175776363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18807237271714514852889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6068906585013403685684267101743650928078048764465373291152480053515605463412119483869288755908133183601123295381134177985031881267149622692806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18807147588002741485568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 18807237271714514852889 * (6068906585013403685684267101743650928078048764465373291152480053515605463412119483869288755908133183601123295381134177985031881267149622692806656 : Int) = (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 6068935525184495714321739340054145505138041030511703361096102763885297779582278972203349242122317627631473637700839050708369011545437566175776363 * (18807147588002741485568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))) = N3.frac (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269) (6068906585013403685684267101743650928078048764465373291152480053515605463412119483869288755908133183601123295381134177985031881267149622692806656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6068906585013403685684267101743650928078048764465373291152480053515605463412119483869288755908133183601123295381134177985031881267149622692806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * (3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 : Int) = (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 1 * 6068906585013403685684267101743650928078048764465373291152480053515605463412119483869288755908133183601123295381134177985031881267149622692806656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2)))) = N3.frac (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269) (3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G027082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G027082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1094720069553 : Int) * 68719476736 - (68420004347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1094720069552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68420004347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1094720069552 : Int) = (1 : Int) * 1099511627776 * (68420004347 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) / q11EdgeS003G027082P01LogDown) = N3.frac (1) (1094720069552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180863931130895258395255331343870532473973697095928607437587841627066039939798380052615741993897639664483462016927832974568 : Int) * 3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 - (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265) * (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) = (-5102301969187666060598895226196798552875648182253865292584436581876104385216387679490132238005529614767189632104687902791973934111620861340340501 : Int) * 41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 * 3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) = N3.frac (-5102301969187666060598895226196798552875648182253865292584436581876104385216387679490132238005529614767189632104687902791973934111620861340340501) (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5102301969187666060598895226196798552875648182253865292584436581876104385216387679490132238005529614767189632104687902791973934111620861340340501 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) * (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Int) = (153966542348580088892232454060733919620450991102945967568840349805747310481911697027011614976821536474152089110887540762250333988222659255277196544749791667711227 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogK : Rat) * L2.lo)) = N3.frac (153966542348580088892232454060733919620450991102945967568840349805747310481911697027011614976821536474152089110887540762250333988222659255277196544749791667711227) (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180863931130895258395255331343870532473973697095928607437587841627066039939798380052615741993897639664483462016927832974568 : Int) * 3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 + (155825393666567322348078597643869872545598877460311145003213082779533140327016398812650611591346908958239781269 : Int) * 41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265) * (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) = (-5102301969187666060598895226196678567322524925415657272064250802074244274080743239908479763931789374249137829477602161821048596991723016708763371 : Int) * 41412075281432798405854460781646152537178406768396237417721246083258870672839877348029090965282883812362200693700602213559265 * 3034453292506701842842133550871825464039024382232686645576240026757802731706059741934644377954066591800561647690567088992515940633574811346403328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) = N3.frac (-5102301969187666060598895226196678567322524925415657272064250802074244274080743239908479763931789374249137829477602161821048596991723016708763371) (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1094720069552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5102301969187666060598895226196678567322524925415657272064250802074244274080743239908479763931789374249137829477602161821048596991723016708763371 : Int) * 1094720069552 + (1 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) * (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) = (-5102301968120485006639432035147243503365215992267205184938369485602858817448953584058035032005172439734143485301621446904852998655269511111978731 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 * 1094720069552 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) / q11EdgeS003G027082P01LogDown)) = N3.frac (-5102301968120485006639432035147243503365215992267205184938369485602858817448953584058035032005172439734143485301621446904852998655269511111978731) (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5102301968120485006639432035147243503365215992267205184938369485602858817448953584058035032005172439734143485301621446904852998655269511111978731 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280) * (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Int) = (153966542348681863208666932079139806792053132962397067509612989640207799209944871438407222477795621631195805762596877780413400223209735824715425060783713157878533 : Int) * 1168264517615080209494221417085652803655024387159584358546852410301754051706833000644838085512315637843216234360868329262118637143926302368365281280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) / q11EdgeS003G027082P01LogDown)) + ((q11EdgeS003G027082P01LogK : Rat) * L2.hi)) = N3.frac (153966542348681863208666932079139806792053132962397067509612989640207799209944871438407222477795621631195805762596877780413400223209735824715425060783713157878533) (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1519444740357 : Int) * 111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 ≤ (153966542348580088892232454060733919620450991102945967568840349805747310481911697027011614976821536474152089110887540762250333988222659255277196544749791667711227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42570878248650506798629570479395130517068317034005456369689406799678023243192637500438757018174871686649009537859413875538899471530783193230263202052899080241152 rfl
  have hInt115 : (153966542348580088892232454060733919620450991102945967568840349805747310481911697027011614976821536474152089110887540762250333988222659255277196544749791667711227 : Int) * 1099511627776 < ((1519444740357 : Int)+1) * 111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68843508273173396236936894620478679645955096353253488956815530401035520811490380291770685646192388086912109003940925752882754003651397437297736797947100919758847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogK : Rat) * L2.lo))) = N3.frac (1519444740357) 1099511627776 := root129_rdn_cert (1519444740357 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1519444740359 : Int)-1) * 111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 < (153966542348681863208666932079139806792053132962397067509612989640207799209944871438407222477795621631195805762596877780413400223209735824715425060783713157878533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43058536055489238229410998089188958087191209399328926555415609715219839190604707000641190967385099626937488654306107681061527182925132109020196488495097716932607 rfl
  have hInt119 : (153966542348681863208666932079139806792053132962397067509612989640207799209944871438407222477795621631195805762596877780413400223209735824715425060783713157878533 : Int) * 1099511627776 ≤ (1519444740359 : Int) * 111414386521823903035566465099873810163023413387258945326504937200713544054683017792209442664367259773561118541800339628421653475182180630528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68355850466334664806155467010684852075832203987930018771089327485493704864078310791568251696982160146623629887494231947360126292257048521507803511504902283067392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) / q11EdgeS003G027082P01LogDown)) + ((q11EdgeS003G027082P01LogK : Rat) * L2.hi))) = N3.frac (1519444740359) 1099511627776 := root129_rup_cert (1519444740359 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082P01LogPositive.lo = N3.frac (1519444740357) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082P01LogPositive.hi = N3.frac (1519444740359) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1519444740357 : Int) * 1099511627776 = (1519444740357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogK : Rat) * L2.lo))) = q11EdgeS003G027082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1519444740359 : Int) * 1099511627776 = (1519444740359 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082P01LogY * q11EdgeS003G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P01LogY) * q11EdgeS003G027082P01LogP6) / ((1 : Rat) - (q11EdgeS003G027082P01LogY ^ 2))))) + ((q11EdgeS003G027082P01LogUp - q11EdgeS003G027082P01LogDown) / q11EdgeS003G027082P01LogDown)) + ((q11EdgeS003G027082P01LogK : Rat) * L2.hi))) = q11EdgeS003G027082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082P01LogValue : QI := ⟨((1519444740357 : Rat) / 1099511627776), ((1519444740359 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P01LogValue_exact : logI q11EdgeS003G027082P01LogArgument = q11EdgeS003G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P01LogArgument q11EdgeS003G027082P01LogK q11EdgeS003G027082P01LogPositive q11EdgeS003G027082P01LogValue q11EdgeS003G027082P01LogK_exact q11EdgeS003G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01LogArgument = N3.frac (16472989196813825114720335516869329) (4136272749051789171057946506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt7 : (0 : Int) * 4136272749051789171057946506250000 < (16472989196813825114720335516869329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16472989196813825114720335516869328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P01LogPositive.lo = N3.frac (1519444740357) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P01LogPositive.hi = N3.frac (1519444740359) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082P01LogValue.lo = N3.frac (1519444740357) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P01LogValue.hi = N3.frac (1519444740359) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1519444740357 : Int) * 1099511627776 = (1519444740357 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P01LogPositive.lo = q11EdgeS003G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1519444740359 : Int) * 1099511627776 = (1519444740359 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082P01LogPositive.hi = q11EdgeS003G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P01AtanMagnitude : Rat := ((126009860070815927 : Rat) / 24382460125000000)
def q11EdgeS003G027082P01AtanReduced : Rat := ((24382460125000000 : Rat) / 126009860070815927)
def q11EdgeS003G027082P01AtanRatio : Rat := ((-28480019570815927 : Rat) / 528421900408263708)
def q11EdgeS003G027082P01AtanDown : Rat := ((-29629839957 : Rat) / 549755813888)
def q11EdgeS003G027082P01AtanUp : Rat := ((-59259679913 : Rat) / 1099511627776)
def q11EdgeS003G027082P01AtanIndex : Nat := 1
theorem q11EdgeS003G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P01AtanArgument = q11EdgeS003G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P01AtanArgument = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24382460125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382460124999999 rfl
  have hInt5 : (0 : Int) * 24382460125000000 ≤ (126009860070815927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126009860070815927 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P01AtanMagnitude = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hInt8 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126009860070815927 : Int) * 24382460125000000 = (126009860070815927 : Int) * 24382460125000000 := rfl
  have hBridge11 : q11EdgeS003G027082P01AtanArgument = q11EdgeS003G027082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P01AtanMagnitude = q11EdgeS003G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P01AtanMagnitude = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24382460125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382460124999999 rfl
  have hInt5 : (1 : Int) * 24382460125000000 < (126009860070815927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101627399945815926 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24382460125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24382460125000000 * (126009860070815927 : Int) = (24382460125000000 : Int) * 1 * (126009860070815927 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P01AtanMagnitude) = N3.frac (24382460125000000) (126009860070815927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P01AtanReduced = N3.frac (24382460125000000) (126009860070815927) := rfl
  have hInt14 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24382460125000000 : Int) * 126009860070815927 = (24382460125000000 : Int) * 126009860070815927 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P01AtanMagnitude) = q11EdgeS003G027082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P01AtanIndex_exact : atIdx q11EdgeS003G027082P01AtanReduced = q11EdgeS003G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P01AtanReduced = N3.frac (24382460125000000) (126009860070815927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (126009860070815927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126009860070815926 rfl
  have hInt12 : (1 : Int) * 126009860070815927 ≤ (24382460125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69049820929184073 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (126009860070815927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126009860070815926 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (24382460125000000 : Int) * 8 < (3 : Int) * 126009860070815927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182969899212447780 rfl
  have hBridge25 : q11EdgeS003G027082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P01AtanIndex]
theorem q11EdgeS003G027082P01AtanRatio_exact : (q11EdgeS003G027082P01AtanReduced - (q11EdgeS003G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P01AtanReduced * ((q11EdgeS003G027082P01AtanIndex : Rat) / 4)) = q11EdgeS003G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P01AtanReduced = N3.frac (24382460125000000) (126009860070815927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504039440283263708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24382460125000000 : Int) * 4 - (1 : Int) * 126009860070815927) * (504039440283263708 : Int) = (-28480019570815927 : Int) * 126009860070815927 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P01AtanReduced - ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-28480019570815927) (504039440283263708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24382460125000000 : Int) * (1 : Int) * (126009860070815927 : Int) = (6095615031250000 : Int) * 126009860070815927 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P01AtanReduced * ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6095615031250000) (126009860070815927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 126009860070815927 + (6095615031250000 : Int) * 1) * (126009860070815927 : Int) = (132105475102065927 : Int) * 1 * 126009860070815927 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P01AtanReduced * ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (132105475102065927) (126009860070815927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (504039440283263708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126009860070815927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (528421900408263708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132105475102065927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-28480019570815927 : Int) * 126009860070815927 * (528421900408263708 : Int) = (-28480019570815927 : Int) * 504039440283263708 * (132105475102065927 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P01AtanReduced - ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P01AtanReduced * ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-28480019570815927) (528421900408263708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P01AtanRatio = N3.frac (-28480019570815927) (528421900408263708) := rfl
  have hInt35 : (528421900408263708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (528421900408263708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-28480019570815927 : Int) * 528421900408263708 = (-28480019570815927 : Int) * 528421900408263708 := rfl
  have hBridge38 : ((q11EdgeS003G027082P01AtanReduced - ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P01AtanReduced * ((q11EdgeS003G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P01AtanDown_exact : rdn q11EdgeS003G027082P01AtanRatio = q11EdgeS003G027082P01AtanDown := by
  have hBridge1 : q11EdgeS003G027082P01AtanRatio = N3.frac (-28480019570815927) (528421900408263708) := rfl
  have hInt2 : 0 < (528421900408263708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59259679914 : Int) * 528421900408263708 ≤ (-28480019570815927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341136456346372760 rfl
  have hInt4 : (-28480019570815927 : Int) * 1099511627776 < ((-59259679914 : Int)+1) * 528421900408263708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187285444061890947 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P01AtanRatio) = N3.frac (-59259679914) 1099511627776 := root129_rdn_cert (-59259679914 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59259679914 : Int) * 549755813888 = (-29629839957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P01AtanRatio) = q11EdgeS003G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P01AtanUp_exact : rup q11EdgeS003G027082P01AtanRatio = q11EdgeS003G027082P01AtanUp := by
  have hBridge1 : q11EdgeS003G027082P01AtanRatio = N3.frac (-28480019570815927) (528421900408263708) := rfl
  have hInt2 : 0 < (528421900408263708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59259679913 : Int)-1) * 528421900408263708 < (-28480019570815927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341136456346372759 rfl
  have hInt4 : (-28480019570815927 : Int) * 1099511627776 ≤ (-59259679913 : Int) * 528421900408263708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187285444061890948 rfl
  have hBridge5 : (rup q11EdgeS003G027082P01AtanRatio) = N3.frac (-59259679913) 1099511627776 := root129_rup_cert (-59259679913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P01AtanUp = N3.frac (-59259679913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59259679913 : Int) * 1099511627776 = (-59259679913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P01AtanRatio) = q11EdgeS003G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P01AtanH0 : Rat := ((969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G027082P01AtanH1 : Rat := ((3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G027082P01AtanH2 : Rat := ((2121337186104725410745733458819820060833920306957786957263786463971965093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G027082P01AtanH3 : Rat := ((1002517663119113682494579517026301565065492306135 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G027082P01AtanH4 : Rat := ((3316644657197333326585343 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P01AtanP1 : Rat := ((877927415877433761849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G027082P01AtanP2 : Rat := ((770756547549228534517526387102487647898801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G027082P01AtanP3 : Rat := ((676668304060506609539077447782702844846682075531315721886643049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G027082P01AtanP4 : Rat := ((594065655590006186858849881337267103266328486964781200444360964295802609030337237601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G027082P01AtanP5 : Rat := ((521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G027082P01AtanP6 : Rat := ((457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G027082P01AtanH6_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 6 0 = q11EdgeS003G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P01AtanH5_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 5 1 = q11EdgeS003G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-877927415877433761849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH6)) = q11EdgeS003G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 5 0 q11EdgeS003G027082P01AtanH6 q11EdgeS003G027082P01AtanH5 q11EdgeS003G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e0a591774825636 : q11EdgeS003G027082P01AtanH4 = N3.frac (3316644657197333326585343) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanH4_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 4 2 = q11EdgeS003G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH4 = N3.frac (3316644657197333326585343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e0a591774825636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-877927415877433761849 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-877927415877433761849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH5) = N3.frac (-877927415877433761849) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-877927415877433761849 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316644657197333326585343 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH5)) = N3.frac (3316644657197333326585343) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316644657197333326585343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316644657197333326585343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH5)) = q11EdgeS003G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 4 1 q11EdgeS003G027082P01AtanH5 q11EdgeS003G027082P01AtanH4 q11EdgeS003G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a8dbbafb4be9851 : q11EdgeS003G027082P01AtanH3 = N3.frac (1002517663119113682494579517026301565065492306135) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanH3_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 3 3 = q11EdgeS003G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH3 = N3.frac (1002517663119113682494579517026301565065492306135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a8dbbafb4be9851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH4 = N3.frac (3316644657197333326585343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e0a591774825636
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-877927415877433761849 : Int) * (3316644657197333326585343 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-323530363697439110064829352306144421137331023 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH4) = N3.frac (-323530363697439110064829352306144421137331023) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-323530363697439110064829352306144421137331023 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002517663119113682494579517026301565065492306135 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH4)) = N3.frac (1002517663119113682494579517026301565065492306135) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002517663119113682494579517026301565065492306135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002517663119113682494579517026301565065492306135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH4)) = q11EdgeS003G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 3 2 q11EdgeS003G027082P01AtanH4 q11EdgeS003G027082P01AtanH3 q11EdgeS003G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d921cdac17d85b7 : q11EdgeS003G027082P01AtanH2 = N3.frac (2121337186104725410745733458819820060833920306957786957263786463971965093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanH2_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 2 4 = q11EdgeS003G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH2 = N3.frac (2121337186104725410745733458819820060833920306957786957263786463971965093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d921cdac17d85b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH3 = N3.frac (1002517663119113682494579517026301565065492306135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a8dbbafb4be9851
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-877927415877433761849 : Int) * (1002517663119113682494579517026301565065492306135 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-880137741353647156834269352300755704204251294138420345254199391643615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH3) = N3.frac (-880137741353647156834269352300755704204251294138420345254199391643615) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-880137741353647156834269352300755704204251294138420345254199391643615 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121337186104725410745733458819820060833920306957786957263786463971965093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH3)) = N3.frac (2121337186104725410745733458819820060833920306957786957263786463971965093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121337186104725410745733458819820060833920306957786957263786463971965093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121337186104725410745733458819820060833920306957786957263786463971965093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH3)) = q11EdgeS003G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 2 3 q11EdgeS003G027082P01AtanH3 q11EdgeS003G027082P01AtanH2 q11EdgeS003G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef6031da937c15b7 : q11EdgeS003G027082P01AtanH1 = N3.frac (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanH1_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 1 5 = q11EdgeS003G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH1 = N3.frac (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef6031da937c15b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH2 = N3.frac (2121337186104725410745733458819820060833920306957786957263786463971965093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d921cdac17d85b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-877927415877433761849 : Int) * (2121337186104725410745733458819820060833920306957786957263786463971965093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1862380074001628366494856425806504173972007443262239140467555342182769499468491633023903136957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH2) = N3.frac (-1862380074001628366494856425806504173972007443262239140467555342182769499468491633023903136957) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1862380074001628366494856425806504173972007443262239140467555342182769499468491633023903136957 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH2)) = N3.frac (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH2)) = q11EdgeS003G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 1 4 q11EdgeS003G027082P01AtanH2 q11EdgeS003G027082P01AtanH1 q11EdgeS003G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9e2b638d30ae430 : q11EdgeS003G027082P01AtanH0 = N3.frac (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanH0_exact : hsum (-q11EdgeS003G027082P01AtanDown ^ 2) 0 6 = q11EdgeS003G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge8 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (-877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P01AtanH0 = N3.frac (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d9e2b638d30ae430
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P01AtanH1 = N3.frac (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef6031da937c15b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-877927415877433761849 : Int) * (3206737113018426293502403543516633472329807575745648112381765376987336825976385977283898616646089 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-938427475676843083853052031069381920258683158184082618801251934997577139108484665910537881374666769430146667581086187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH1) = N3.frac (-938427475676843083853052031069381920258683158184082618801251934997577139108484665910537881374666769430146667581086187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-938427475676843083853052031069381920258683158184082618801251934997577139108484665910537881374666769430146667581086187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH1)) = N3.frac (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P01AtanDown ^ 2)) * q11EdgeS003G027082P01AtanH1)) = q11EdgeS003G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P01AtanDown ^ 2) 0 5 q11EdgeS003G027082P01AtanH1 q11EdgeS003G027082P01AtanH0 q11EdgeS003G027082P01AtanH1_exact hBridge33
theorem q11EdgeS003G027082P01AtanP0_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02919d9fe507f18c : q11EdgeS003G027082P01AtanP1 = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP1_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP1 = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02919d9fe507f18c
  have hBridge2 : q11EdgeS003G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP0 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877927415877433761849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (877927415877433761849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP0 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 0 q11EdgeS003G027082P01AtanP0 q11EdgeS003G027082P01AtanP1 q11EdgeS003G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_babec80204ea2edf : q11EdgeS003G027082P01AtanP2 = N3.frac (770756547549228534517526387102487647898801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP2_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP2 = N3.frac (770756547549228534517526387102487647898801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_babec80204ea2edf
  have hBridge2 : q11EdgeS003G027082P01AtanP1 = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02919d9fe507f18c
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877927415877433761849 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (770756547549228534517526387102487647898801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP1 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (770756547549228534517526387102487647898801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770756547549228534517526387102487647898801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (770756547549228534517526387102487647898801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP1 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 1 q11EdgeS003G027082P01AtanP1 q11EdgeS003G027082P01AtanP2 q11EdgeS003G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ada4160fe32fb1ff : q11EdgeS003G027082P01AtanP3 = N3.frac (676668304060506609539077447782702844846682075531315721886643049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP3_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP3 = N3.frac (676668304060506609539077447782702844846682075531315721886643049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ada4160fe32fb1ff
  have hBridge2 : q11EdgeS003G027082P01AtanP2 = N3.frac (770756547549228534517526387102487647898801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_babec80204ea2edf
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770756547549228534517526387102487647898801 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (676668304060506609539077447782702844846682075531315721886643049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP2 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (676668304060506609539077447782702844846682075531315721886643049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (676668304060506609539077447782702844846682075531315721886643049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (676668304060506609539077447782702844846682075531315721886643049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP2 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 2 q11EdgeS003G027082P01AtanP2 q11EdgeS003G027082P01AtanP3 q11EdgeS003G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_303cfb332fccd54c : q11EdgeS003G027082P01AtanP4 = N3.frac (594065655590006186858849881337267103266328486964781200444360964295802609030337237601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP4_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP4 = N3.frac (594065655590006186858849881337267103266328486964781200444360964295802609030337237601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_303cfb332fccd54c
  have hBridge2 : q11EdgeS003G027082P01AtanP3 = N3.frac (676668304060506609539077447782702844846682075531315721886643049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ada4160fe32fb1ff
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (676668304060506609539077447782702844846682075531315721886643049 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (594065655590006186858849881337267103266328486964781200444360964295802609030337237601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP3 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (594065655590006186858849881337267103266328486964781200444360964295802609030337237601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (594065655590006186858849881337267103266328486964781200444360964295802609030337237601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (594065655590006186858849881337267103266328486964781200444360964295802609030337237601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP3 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 3 q11EdgeS003G027082P01AtanP3 q11EdgeS003G027082P01AtanP4 q11EdgeS003G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3aa7e30c3a46676e : q11EdgeS003G027082P01AtanP5 = N3.frac (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP5_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP5 = N3.frac (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3aa7e30c3a46676e
  have hBridge2 : q11EdgeS003G027082P01AtanP4 = N3.frac (594065655590006186858849881337267103266328486964781200444360964295802609030337237601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_303cfb332fccd54c
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (594065655590006186858849881337267103266328486964781200444360964295802609030337237601 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP4 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP4 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 4 q11EdgeS003G027082P01AtanP4 q11EdgeS003G027082P01AtanP5 q11EdgeS003G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f297e949fd7f31f9 : q11EdgeS003G027082P01AtanP6 = N3.frac (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanP6_exact : (q11EdgeS003G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P01AtanP6 = N3.frac (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f297e949fd7f31f9
  have hBridge2 : q11EdgeS003G027082P01AtanP5 = N3.frac (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3aa7e30c3a46676e
  have hBridge3 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29629839957 : Int) * (-29629839957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877927415877433761849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P01AtanDown ^ 2) = (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanDown) := pow_two q11EdgeS003G027082P01AtanDown
  have hBridge10 : (q11EdgeS003G027082P01AtanDown ^ 2) = N3.frac (877927415877433761849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521546525873667694432628590340228331294471358237741314998775001392211031217174886027524511968352362084249 : Int) * (877927415877433761849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P01AtanP5 * (q11EdgeS003G027082P01AtanDown ^ 2)) = N3.frac (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P01AtanP5 * (q11EdgeS003G027082P01AtanDown ^ 2)) = q11EdgeS003G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P01AtanDown ^ 2) 5 q11EdgeS003G027082P01AtanP5 q11EdgeS003G027082P01AtanP6 q11EdgeS003G027082P01AtanP5_exact hBridge19
def q11EdgeS003G027082P01AtanSeries : QI := ⟨((-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357 : Rat) / (5005 * 2 ^ 507)), ((-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G027082P01AtanShifted : QI := ⟨((38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283 : Rat) / (477313995361328125 * 2 ^ 507)), ((38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G027082P01AtanPositive : QI := ⟨((275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Rat) / (477313995361328125 * 2 ^ 507)), ((275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G027082P01AtanValue : QI := ⟨((758477168847 : Rat) / 549755813888), ((47404823053 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_bc8dc1262210e854 : q11EdgeS003G027082P01AtanSeries.lo = N3.frac (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aea3f7c965697fbd : q11EdgeS003G027082P01AtanSeries.hi = N3.frac (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanSeries_exact : atser q11EdgeS003G027082P01AtanRatio = q11EdgeS003G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P01AtanRatio q11EdgeS003G027082P01AtanDown q11EdgeS003G027082P01AtanUp q11EdgeS003G027082P01AtanH0 q11EdgeS003G027082P01AtanP6 q11EdgeS003G027082P01AtanSeries
    q11EdgeS003G027082P01AtanDown_exact q11EdgeS003G027082P01AtanUp_exact q11EdgeS003G027082P01AtanH0_exact q11EdgeS003G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01AtanDown = N3.frac (-29629839957) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082P01AtanUp = N3.frac (-59259679913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P01AtanH0 = N3.frac (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d9e2b638d30ae430
  have hBridge7 : q11EdgeS003G027082P01AtanP6 = N3.frac (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f297e949fd7f31f9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-29629839957 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29629839956 rfl
  have hBridge11 : q11EdgeS003G027082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-29629839957 : Int) * (969927005203483124706702496036469262236906092466084523279444697545617007310582784799336982638989654620045167013578860053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-28738781934151511204009867522773011075429391338608327875204587176108902633429866906003727155304550974570643942723677269168890537721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) = N3.frac (-28738781934151511204009867522773011075429391338608327875204587176108902633429866906003727155304550974570643942723677269168890537721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082P01AtanDown) = N3.frac (29629839957) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29629839957) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29629839957 : Int) * (457879993720122225718856566429454567114775330854515043749901142447188468069286588701625547186770811347217973484282554340016401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) = N3.frac (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat)) = N3.frac (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-28738781934151511204009867522773011075429391338608327875204587176108902633429866906003727155304550974570643942723677269168890537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) - (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat))) = N3.frac (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-28738781934151511204009867522773011075429391338608327875204587176108902633429866906003727155304550974570643942723677269168890537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13566910933439386598528349340343277754413508303231004797158423985281653633508966410395649388886570727857108111533161740061841722385134757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112914930389528188894331019785985266957295425127382206794909622495996344617921422427117133676608911564546148172155942893902808911337019336330261561387029467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) + (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat))) = N3.frac (-112914930389528188894331019785985266957295425127382206794909622495996344617921422427117133676608911564546148172155942893902808911337019336330261561387029467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59259679913 : Int) * 549755813888 - (-29629839957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G027082P01AtanUp - q11EdgeS003G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-112914930389528188894331019785985266957295425127382206794909622495996344617921422427117133676608911564546148172155942893902808911337019336330261561387029467 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) + (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P01AtanUp - q11EdgeS003G027082P01AtanDown)) = N3.frac (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082P01AtanSeries.lo = N3.frac (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc8dc1262210e854
  have hBridge53 : q11EdgeS003G027082P01AtanSeries.hi = N3.frac (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aea3f7c965697fbd
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) - (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat))) = q11EdgeS003G027082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082P01AtanDown * q11EdgeS003G027082P01AtanH0) + (((-q11EdgeS003G027082P01AtanDown) * q11EdgeS003G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P01AtanUp - q11EdgeS003G027082P01AtanDown)) = q11EdgeS003G027082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ed0998ab13f04136 : q11EdgeS003G027082P01AtanShifted.lo = N3.frac (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c35bed01cca3cf7e : q11EdgeS003G027082P01AtanShifted.hi = N3.frac (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanShifted_exact : atanS q11EdgeS003G027082P01AtanReduced = q11EdgeS003G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P01AtanReduced q11EdgeS003G027082P01AtanRatio q11EdgeS003G027082P01AtanIndex q11EdgeS003G027082P01AtanSeries q11EdgeS003G027082P01AtanShifted
    q11EdgeS003G027082P01AtanIndex_exact q11EdgeS003G027082P01AtanRatio_exact q11EdgeS003G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P01AtanSeries.lo = N3.frac (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc8dc1262210e854
  have hBridge9 : q11EdgeS003G027082P01AtanSeries.hi = N3.frac (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aea3f7c965697fbd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-112914930389528199340852438534312947824124417191706077693311015983870038429907891093990431478513047569196177614815403343876054791871559183948387797940792357 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P01AtanSeries.lo) = N3.frac (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-112914930387620919424808126583096485934942544590239661176740899276996090640513587276629715838632577086295076722491033983958638971445452305290852641958564827 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P01AtanSeries.hi) = N3.frac (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P01AtanShifted.lo = N3.frac (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed0998ab13f04136
  have hBridge21 : q11EdgeS003G027082P01AtanShifted.hi = N3.frac (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35bed01cca3cf7e
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P01AtanSeries.lo) = q11EdgeS003G027082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P01AtanSeries.hi) = q11EdgeS003G027082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_115c839740e6a721 : q11EdgeS003G027082P01AtanPositive.lo = N3.frac (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2093d8e87224596e : q11EdgeS003G027082P01AtanPositive.hi = N3.frac (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P01AtanPositive_exact : atanP q11EdgeS003G027082P01AtanMagnitude = q11EdgeS003G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P01AtanMagnitude q11EdgeS003G027082P01AtanReduced q11EdgeS003G027082P01AtanShifted q11EdgeS003G027082P01AtanPositive
    q11EdgeS003G027082P01AtanReduced_exact q11EdgeS003G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01AtanMagnitude = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24382460125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382460124999999 rfl
  have hInt7 : (1 : Int) * 24382460125000000 < (126009860070815927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101627399945815926 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P01AtanShifted.lo = N3.frac (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed0998ab13f04136
  have hBridge24 : q11EdgeS003G027082P01AtanShifted.hi = N3.frac (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35bed01cca3cf7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (38225292183763839864115847242035743298058190779076113925905851716924838992216286912128301702938235663818228383685740388462776846126178408902978562670532402007065944695061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P01AtanShifted.hi) = N3.frac (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (38225292183581947476702970934614857206407001709688899002207211291468982111755218245529511538893106660619419981031120805486273100945565172815158028684503772092651655618283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P01AtanShifted.lo) = N3.frac (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P01AtanPositive.lo = N3.frac (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_115c839740e6a721
  have hBridge46 : q11EdgeS003G027082P01AtanPositive.hi = N3.frac (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2093d8e87224596e
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P01AtanShifted.hi) = q11EdgeS003G027082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P01AtanShifted.lo) = q11EdgeS003G027082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P01AtanValue_exact : atanI q11EdgeS003G027082P01AtanArgument = q11EdgeS003G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P01AtanArgument q11EdgeS003G027082P01AtanMagnitude q11EdgeS003G027082P01AtanPositive q11EdgeS003G027082P01AtanValue
    q11EdgeS003G027082P01AtanMagnitude_exact q11EdgeS003G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01AtanArgument = N3.frac (126009860070815927) (24382460125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24382460125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382460124999999 rfl
  have hInt7 : (0 : Int) * 24382460125000000 ≤ (126009860070815927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126009860070815927 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P01AtanPositive.lo = N3.frac (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_115c839740e6a721
  have hBridge10 : q11EdgeS003G027082P01AtanPositive.hi = N3.frac (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2093d8e87224596e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1516954337694 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154254688256940415631207270206753986728585137771367137124664804801339134631245838507058963462336786101523138599058542508554012485936327051711150748938372440225656428560384 rfl
  have hInt13 : (275920934195094896707783141308655967543541104114748844812806473677397767808248959027116028099848864915156880475877154229731521323629302485833129455702608658966850609831659 : Int) * 1099511627776 < ((1516954337694 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45737010870503310680023374722715419482893053640321574683976226660100680444503626180328326724322763538860013916303251380619966627981597658151023086325627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P01AtanPositive.lo) = N3.frac (1516954337694) 1099511627776 := root129_rdn_cert (1516954337694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1516954337696 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154255785193357124720977732200463429785858175636602955658061953177155646187198584854158125614656526255805764813402457876735981924054401351019463105632971359772639003410431 rfl
  have hInt17 : (275920934195276789096195976111714072266748446408783406767562505059912068247753232851022017339272741241792625329465071560909940831386724691366819885258226912430575768084757 : Int) * 1099511627776 ≤ (1516954337696 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45735913934086601590252912729005976425620015775085756150579078284284168888550879833229164572003023384577387701959336012437997189863523358842710729631028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G027082P01AtanPositive.hi) = N3.frac (1516954337696) 1099511627776 := root129_rup_cert (1516954337696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P01AtanValue.lo = N3.frac (758477168847) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G027082P01AtanValue.hi = N3.frac (47404823053) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1516954337694 : Int) * 549755813888 = (758477168847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P01AtanPositive.lo) = q11EdgeS003G027082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1516954337696 : Int) * 34359738368 = (47404823053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P01AtanPositive.hi) = q11EdgeS003G027082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P01 : EV := ⟨⟨((-45322408263 : Rat) / 549755813888), ((-45322408261 : Rat) / 549755813888)⟩, ⟨((1519444740357 : Rat) / 2199023255552), ((1519444740359 : Rat) / 2199023255552)⟩, ⟨((758477168847 : Rat) / 549755813888), ((47404823053 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G027082P01AtU_exact : edge q11EdgeS003G027082P01U q11EdgeS003G027082Y = q11EdgeS003G027082P01 := by
  refine q11Edge082_exact q11EdgeS003G027082P01U q11EdgeS003G027082Y q11EdgeS003G027082P01LogArgument q11EdgeS003G027082P01AtanArgument q11EdgeS003G027082P01LogValue q11EdgeS003G027082P01AtanValue q11EdgeS003G027082P01
    q11EdgeS003G027082P01LogArgument_exact q11EdgeS003G027082P01AtanArgument_exact q11EdgeS003G027082P01LogValue_exact q11EdgeS003G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P01U = N3.frac (126009860070815927) (64313861251302500) := rfl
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
  have hInt17 : 0 < (64313861251302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64313861251302499 rfl
  have hInt18 : (0 : Int) * 64313861251302500 ≤ (126009860070815927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126009860070815927 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P01LogValue.lo = N3.frac (1519444740357) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P01LogValue.hi = N3.frac (1519444740359) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1519444740357 : Int) * (2199023255552 : Int) = (1519444740357 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) = N3.frac (1519444740357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1519444740359 : Int) * (2199023255552 : Int) = (1519444740359 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) = N3.frac (1519444740359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P01AtanValue.lo = N3.frac (758477168847) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G027082P01AtanValue.hi = N3.frac (47404823053) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1519444740357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-679578515195 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-679578515195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126009860070815927 : Int) * (-679578515195 : Int) * (28285535309191769590071296000 : Int) = (-17126718721370961044563502153 : Int) * 64313861251302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (-17126718721370961044563502153) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (758477168847 : Int) * (883922978412242799689728 : Int) = (462338483128371743146875 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.lo) = N3.frac (462338483128371743146875) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17126718721370961044563502153 : Int) * 883922978412242799689728 + (462338483128371743146875 : Int) * 28285535309191769590071296000) * (28285535309191769590071296000 : Int) = (-2331887261263065263863502153 : Int) * 28285535309191769590071296000 * 883922978412242799689728 := rfl
  have hBridge57 : ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.lo)) = N3.frac (-2331887261263065263863502153) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1519444740359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-679578515193 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-679578515193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126009860070815927 : Int) * (-679578515193 : Int) * (141427676545958847950356480000 : Int) = (-85633593606602785502675878911 : Int) * 64313861251302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (-85633593606602785502675878911) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (55245186150765174980608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (47404823053 : Int) * (55245186150765174980608 : Int) = (28896155195561331540625 : Int) * 25725544500521 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.hi) = N3.frac (28896155195561331540625) (55245186150765174980608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (55245186150765174980608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-85633593606602785502675878911 : Int) * 55245186150765174980608 + (28896155195561331540625 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (-11659436305965776758675878911 : Int) * 141427676545958847950356480000 * 55245186150765174980608 := rfl
  have hBridge77 : ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.hi)) = N3.frac (-11659436305965776758675878911) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28285535309191769590071296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-90644816526 : Int) * 28285535309191769590071296000 ≤ (-2331887261263065263863502153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19911157823396654257927094272 rfl
  have hInt80 : (-2331887261263065263863502153 : Int) * 1099511627776 < ((-90644816526 : Int)+1) * 28285535309191769590071296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8374377485795115332144201727 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.lo))) = N3.frac (-90644816526) 1099511627776 := root129_rdn_cert (-90644816526 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-90644816522 : Int)-1) * 141427676545958847950356480000 < (-11659436305965776758675878911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59606565888572990223038808063 rfl
  have hInt84 : (-11659436305965776758675878911 : Int) * 1099511627776 ≤ (-90644816522 : Int) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81821110657385857727317671936 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.hi))) = N3.frac (-90644816522) 1099511627776 := root129_rup_cert (-90644816522 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P01.g.lo = N3.frac (-45322408263) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-90644816526 : Int) * 549755813888 = (-45322408263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.lo))) = q11EdgeS003G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P01.g.hi = N3.frac (-45322408261) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-90644816522 : Int) * 549755813888 = (-45322408261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P01AtanValue.hi))) = q11EdgeS003G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P01.l.lo = N3.frac (1519444740357) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1519444740357 : Int) * 2199023255552 = (1519444740357 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.lo) = q11EdgeS003G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P01.l.hi = N3.frac (1519444740359) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1519444740359 : Int) * 2199023255552 = (1519444740359 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P01LogValue.hi) = q11EdgeS003G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P01.a.lo = N3.frac (758477168847) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (758477168847 : Int) * 549755813888 = (758477168847 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G027082P01AtanValue.lo = q11EdgeS003G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P01.a.hi = N3.frac (47404823053) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (47404823053 : Int) * 34359738368 = (47404823053 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G027082P01AtanValue.hi = q11EdgeS003G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P01_exact : edge (q11EdgeS003G027082X - pinnedEdge 1) q11EdgeS003G027082Y = q11EdgeS003G027082P01 := by
  rw [q11EdgeS003G027082P01U_exact]
  exact q11EdgeS003G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
