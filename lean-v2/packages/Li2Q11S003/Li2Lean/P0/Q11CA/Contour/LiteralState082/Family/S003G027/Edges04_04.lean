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
def q11EdgeS003G027082P04U : Rat := ((203784324203154979 : Rat) / 128627722502605000)
def q11EdgeS003G027082P04LogArgument : Rat := ((43906068237925436229270337492490441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082P04AtanArgument : Rat := ((203784324203154979 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082P04U_exact : q11EdgeS003G027082X - pinnedEdge 4 = q11EdgeS003G027082P04U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (24 : Int) * 128627722502605000) * (128627722502605000 : Int) = (203784324203154979 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 4) = N3.frac (203784324203154979) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P04U = N3.frac (203784324203154979) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203784324203154979 : Int) * 128627722502605000 = (203784324203154979 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 4) = q11EdgeS003G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P04LogArgument_exact : q11EdgeS003G027082P04U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P04LogArgument := by
  have hBridge1 : q11EdgeS003G027082P04U = N3.frac (203784324203154979) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203784324203154979 : Int) * (203784324203154979 : Int) * (16545090996207156684231786025000000 : Int) = (41528050790936576166770337492490441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082P04U * q11EdgeS003G027082P04U) = N3.frac (41528050790936576166770337492490441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04U ^ 2) = (q11EdgeS003G027082P04U * q11EdgeS003G027082P04U) := pow_two q11EdgeS003G027082P04U
  have hBridge8 : (q11EdgeS003G027082P04U ^ 2) = N3.frac (41528050790936576166770337492490441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41528050790936576166770337492490441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P04U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P04LogArgument = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 = (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P04U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P04AtanArgument_exact : q11EdgeS003G027082P04U / q11EdgeS003G027082Y = q11EdgeS003G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P04U = N3.frac (203784324203154979) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (203784324203154979 : Int) * 25725544500521 * (48764920250000000 : Int) = (203784324203154979 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P04U / q11EdgeS003G027082Y) = N3.frac (203784324203154979) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P04AtanArgument = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203784324203154979 : Int) * 48764920250000000 = (203784324203154979 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P04U / q11EdgeS003G027082Y) = q11EdgeS003G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P04LogK : Int := 1
def q11EdgeS003G027082P04LogDown : Rat := ((1458898973979 : Rat) / 1099511627776)
def q11EdgeS003G027082P04LogUp : Rat := ((364724743495 : Rat) / 274877906944)
def q11EdgeS003G027082P04LogY : Rat := ((359387346203 : Rat) / 2558410601755)
theorem q11EdgeS003G027082P04LogK_exact : logRed q11EdgeS003G027082P04LogArgument = q11EdgeS003G027082P04LogK := by
  have hBridge1 : q11EdgeS003G027082P04LogArgument = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6682091340960436705420692288720839 : Int) * 43906068237925436229270337492490441 + (17732411290788057566830975689958013 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P04LogArgument.num = (43906068237925436229270337492490441 : Int) ∧ q11EdgeS003G027082P04LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (-6682091340960436705420692288720839) (17732411290788057566830975689958013) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 43906068237925436229270337492490441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (43906068237925436229270337492490441 : Nat) < 2 ^ (115 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 43906068237925436229270337492490441 = 115 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66180363984828626736927144100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43906068237925436229270337492490441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P04LogArgument / pow2z (2 : Int)) = N3.frac (43906068237925436229270337492490441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66180363984828626736927144100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66180363984828626736927144099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (43906068237925436229270337492490441 : Int) * 3 ≤ (4 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133003251225538198259897563922528677 rfl
  have hBridge42 : (q11EdgeS003G027082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (66180363984828626736927144100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66180363984828626736927144099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (43906068237925436229270337492490441 : Int) * 3 < (2 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642523255880944786043275722528676 rfl
  have hBridge46 : (q11EdgeS003G027082P04LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 113 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43906068237925436229270337492490441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G027082P04LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS003G027082P04LogDown_exact : rdn (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK) = q11EdgeS003G027082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogArgument = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33090181992414313368463572050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43906068237925436229270337492490441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK) = N3.frac (43906068237925436229270337492490441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33090181992414313368463572050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1458898973979 : Int) * 33090181992414313368463572050000000 ≤ (43906068237925436229270337492490441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13904711434623673738705273080089216 rfl
  have hInt18 : (43906068237925436229270337492490441 : Int) * 1099511627776 < ((1458898973979 : Int)+1) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19185470557790639629758298969910783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK)) = N3.frac (1458898973979) 1099511627776 := root129_rdn_cert (1458898973979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P04LogDown = N3.frac (1458898973979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458898973979 : Int) * 1099511627776 = (1458898973979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK)) = q11EdgeS003G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P04LogUp_exact : rup (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK) = q11EdgeS003G027082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogArgument = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33090181992414313368463572050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43906068237925436229270337492490441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (43906068237925436229270337492490441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK) = N3.frac (43906068237925436229270337492490441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33090181992414313368463572050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1458898973980 : Int)-1) * 33090181992414313368463572050000000 < (43906068237925436229270337492490441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13904711434623673738705273080089215 rfl
  have hInt18 : (43906068237925436229270337492490441 : Int) * 1099511627776 ≤ (1458898973980 : Int) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19185470557790639629758298969910784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK)) = N3.frac (1458898973980) 1099511627776 := root129_rup_cert (1458898973980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P04LogUp = N3.frac (364724743495) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458898973980 : Int) * 274877906944 = (364724743495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P04LogArgument / pow2z q11EdgeS003G027082P04LogK)) = q11EdgeS003G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P04LogY_exact : logCoordinate q11EdgeS003G027082P04LogDown = q11EdgeS003G027082P04LogY := by
  have hBridge1 : q11EdgeS003G027082P04LogDown = N3.frac (1458898973979) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1458898973979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (359387346203 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P04LogDown - (1 : Rat)) = N3.frac (359387346203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1458898973979 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2558410601755 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P04LogDown + (1 : Rat)) = N3.frac (2558410601755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359387346203 : Int) * 1099511627776 * (2558410601755 : Int) = (359387346203 : Int) * 1099511627776 * (2558410601755 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P04LogDown - (1 : Rat)) / (q11EdgeS003G027082P04LogDown + (1 : Rat))) = N3.frac (359387346203) (2558410601755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P04LogDown = ((q11EdgeS003G027082P04LogDown - (1 : Rat)) / (q11EdgeS003G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P04LogDown = N3.frac (359387346203) (2558410601755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt23 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359387346203 : Int) * 2558410601755 = (359387346203 : Int) * 2558410601755 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P04LogDown = q11EdgeS003G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P04LogH0 : Rat := ((8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012 : Rat) / 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125)
def q11EdgeS003G027082P04LogH1 : Rat := ((429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143 : Rat) / 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125)
def q11EdgeS003G027082P04LogH2 : Rat := ((39423698321169230514711112864472892521231449582288134718258315388013982269152 : Rat) / 194336649555427975910370445173802562913795350195733690021617362401188335828125)
def q11EdgeS003G027082P04LogH3 : Rat := ((4307615189355626097300901187544116727390095112559103 : Rat) / 29690274912558999024043670392975739216400249822433125)
def q11EdgeS003G027082P04LogH4 : Rat := ((73162546260393708106535156 : Rat) / 648001015910065739698922475)
def q11EdgeS003G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P04LogP1 : Rat := ((129159264610834978517209 : Rat) / 6545464807172381209080025)
def q11EdgeS003G027082P04LogP2 : Rat := ((16682115634811688874596422528471180540309149681 : Rat) / 42843109541932177523872540249604241293506854000625)
def q11EdgeS003G027082P04LogP3 : Rat := ((2154649787545190259051656584032626028995991143765613158665097015360329 : Rat) / 280428065736548305786970339356136454421061111393555108256302110247025015625)
def q11EdgeS003G027082P04LogP4 : Rat := ((278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761 : Rat) / 1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625)
def q11EdgeS003G027082P04LogP5 : Rat := ((35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049 : Rat) / 12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625)
def q11EdgeS003G027082P04LogP6 : Rat := ((4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241 : Rat) / 78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625)
theorem q11EdgeS003G027082P04LogH6_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 6 0 = q11EdgeS003G027082P04LogH6 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P04LogH5_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 5 1 = q11EdgeS003G027082P04LogH5 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6545464807172381209080025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH6)) = q11EdgeS003G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 5 0 q11EdgeS003G027082P04LogH6 q11EdgeS003G027082P04LogH5 q11EdgeS003G027082P04LogH6_exact hBridge32
theorem q11EdgeS003G027082P04LogH4_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 4 2 = q11EdgeS003G027082P04LogH4 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH4 = N3.frac (73162546260393708106535156) (648001015910065739698922475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72000112878896193299880275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (1 : Int) * (72000112878896193299880275 : Int) = (129159264610834978517209 : Int) * 6545464807172381209080025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH5) = N3.frac (129159264610834978517209) (72000112878896193299880275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72000112878896193299880275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648001015910065739698922475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72000112878896193299880275 + (129159264610834978517209 : Int) * 9) * (648001015910065739698922475 : Int) = (73162546260393708106535156 : Int) * 9 * 72000112878896193299880275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH5)) = N3.frac (73162546260393708106535156) (648001015910065739698922475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648001015910065739698922475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648001015910065739698922475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73162546260393708106535156 : Int) * 648001015910065739698922475 = (73162546260393708106535156 : Int) * 648001015910065739698922475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH5)) = q11EdgeS003G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 4 1 q11EdgeS003G027082P04LogH5 q11EdgeS003G027082P04LogH4 q11EdgeS003G027082P04LogH5_exact hBridge32
theorem q11EdgeS003G027082P04LogH3_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 3 3 = q11EdgeS003G027082P04LogH3 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH3 = N3.frac (4307615189355626097300901187544116727390095112559103) (29690274912558999024043670392975739216400249822433125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH4 = N3.frac (73162546260393708106535156) (648001015910065739698922475) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648001015910065739698922475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4241467844651285574863381484710819888057178546061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (73162546260393708106535156 : Int) * (4241467844651285574863381484710819888057178546061875 : Int) = (9449620672048646062502814690470977047559509499604 : Int) * 6545464807172381209080025 * 648001015910065739698922475 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH4) = N3.frac (9449620672048646062502814690470977047559509499604) (4241467844651285574863381484710819888057178546061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4241467844651285574863381484710819888057178546061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29690274912558999024043670392975739216400249822433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4241467844651285574863381484710819888057178546061875 + (9449620672048646062502814690470977047559509499604 : Int) * 7) * (29690274912558999024043670392975739216400249822433125 : Int) = (4307615189355626097300901187544116727390095112559103 : Int) * 7 * 4241467844651285574863381484710819888057178546061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH4)) = N3.frac (4307615189355626097300901187544116727390095112559103) (29690274912558999024043670392975739216400249822433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29690274912558999024043670392975739216400249822433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29690274912558999024043670392975739216400249822433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4307615189355626097300901187544116727390095112559103 : Int) * 29690274912558999024043670392975739216400249822433125 = (4307615189355626097300901187544116727390095112559103 : Int) * 29690274912558999024043670392975739216400249822433125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH4)) = q11EdgeS003G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 3 2 q11EdgeS003G027082P04LogH4 q11EdgeS003G027082P04LogH3 q11EdgeS003G027082P04LogH4_exact hBridge32
theorem q11EdgeS003G027082P04LogH2_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 2 4 = q11EdgeS003G027082P04LogH2 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH2 = N3.frac (39423698321169230514711112864472892521231449582288134718258315388013982269152) (194336649555427975910370445173802562913795350195733690021617362401188335828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH3 = N3.frac (4307615189355626097300901187544116727390095112559103) (29690274912558999024043670392975739216400249822433125) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29690274912558999024043670392975739216400249822433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (4307615189355626097300901187544116727390095112559103 : Int) * (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) = (556368410083635332637023829712379938472379543141396713934842907776315103527 : Int) * 6545464807172381209080025 * 29690274912558999024043670392975739216400249822433125 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH3) = N3.frac (556368410083635332637023829712379938472379543141396713934842907776315103527) (194336649555427975910370445173802562913795350195733690021617362401188335828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194336649555427975910370445173802562913795350195733690021617362401188335828125 + (556368410083635332637023829712379938472379543141396713934842907776315103527 : Int) * 5) * (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) = (39423698321169230514711112864472892521231449582288134718258315388013982269152 : Int) * 5 * 194336649555427975910370445173802562913795350195733690021617362401188335828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH3)) = N3.frac (39423698321169230514711112864472892521231449582288134718258315388013982269152) (194336649555427975910370445173802562913795350195733690021617362401188335828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39423698321169230514711112864472892521231449582288134718258315388013982269152 : Int) * 194336649555427975910370445173802562913795350195733690021617362401188335828125 = (39423698321169230514711112864472892521231449582288134718258315388013982269152 : Int) * 194336649555427975910370445173802562913795350195733690021617362401188335828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH3)) = q11EdgeS003G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 2 3 q11EdgeS003G027082P04LogH3 q11EdgeS003G027082P04LogH2 q11EdgeS003G027082P04LogH3_exact hBridge32
theorem q11EdgeS003G027082P04LogH1_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 1 5 = q11EdgeS003G027082P04LogH1 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH1 = N3.frac (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143) (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH2 = N3.frac (39423698321169230514711112864472892521231449582288134718258315388013982269152) (194336649555427975910370445173802562913795350195733690021617362401188335828125) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194336649555427975910370445173802562913795350195733690021617362401188335828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (39423698321169230514711112864472892521231449582288134718258315388013982269152 : Int) * (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) = (5091935883401627349806763950920358394202394660025380222661770144689778519442969590717175754101836768 : Int) * 6545464807172381209080025 * 194336649555427975910370445173802562913795350195733690021617362401188335828125 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH2) = N3.frac (5091935883401627349806763950920358394202394660025380222661770144689778519442969590717175754101836768) (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 + (5091935883401627349806763950920358394202394660025380222661770144689778519442969590717175754101836768 : Int) * 3) * (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) = (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143 : Int) * 3 * 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH2)) = N3.frac (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143) (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143 : Int) * 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 = (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143 : Int) * 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH2)) = q11EdgeS003G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 1 4 q11EdgeS003G027082P04LogH2 q11EdgeS003G027082P04LogH1 q11EdgeS003G027082P04LogH2_exact hBridge32
theorem q11EdgeS003G027082P04LogH0_exact : hsum (q11EdgeS003G027082P04LogY ^ 2) 0 6 = q11EdgeS003G027082P04LogH0 := by
  have hBridge1 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt2 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge6 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge8 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P04LogH0 = N3.frac (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012) (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P04LogH1 = N3.frac (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143) (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125) := rfl
  have hInt19 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129159264610834978517209 : Int) * (429099836019683626937639868150444801950137906427967908530408086092861276103435404953977275846692071143 : Int) * (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) = (55422219264932215884937492182686497130895206548387454823129542456983287678279364121094237882749247408621234264800599277799887 : Int) * 6545464807172381209080025 * 1272023700408845998763499312598573330667806535303827584923238947844514492751977306089780300277770703125 := rfl
  have hBridge23 : ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH1) = N3.frac (55422219264932215884937492182686497130895206548387454823129542456983287678279364121094237882749247408621234264800599277799887) (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 + (55422219264932215884937492182686497130895206548387454823129542456983287678279364121094237882749247408621234264800599277799887 : Int) * 1) * (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) = (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012 : Int) * 1 * 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH1)) = N3.frac (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012) (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012 : Int) * 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 = (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012 : Int) * 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P04LogY ^ 2) * q11EdgeS003G027082P04LogH1)) = q11EdgeS003G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 0 5 q11EdgeS003G027082P04LogH1 q11EdgeS003G027082P04LogH0 q11EdgeS003G027082P04LogH1_exact hBridge32
theorem q11EdgeS003G027082P04LogP0_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P04LogP0 := by
  have hBridge1 : q11EdgeS003G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P04LogP1_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P04LogP1 := by
  have hBridge1 : q11EdgeS003G027082P04LogP1 = N3.frac (129159264610834978517209) (6545464807172381209080025) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129159264610834978517209 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 1 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP0 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129159264610834978517209 : Int) * 6545464807172381209080025 = (129159264610834978517209 : Int) * 6545464807172381209080025 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP0 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 0 q11EdgeS003G027082P04LogP0 q11EdgeS003G027082P04LogP1 q11EdgeS003G027082P04LogP0_exact hBridge19
theorem q11EdgeS003G027082P04LogP2_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P04LogP2 := by
  have hBridge1 : q11EdgeS003G027082P04LogP2 = N3.frac (16682115634811688874596422528471180540309149681) (42843109541932177523872540249604241293506854000625) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP1 = N3.frac (129159264610834978517209) (6545464807172381209080025) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42843109541932177523872540249604241293506854000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129159264610834978517209 : Int) * (129159264610834978517209 : Int) * (42843109541932177523872540249604241293506854000625 : Int) = (16682115634811688874596422528471180540309149681 : Int) * 6545464807172381209080025 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP1 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (16682115634811688874596422528471180540309149681) (42843109541932177523872540249604241293506854000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42843109541932177523872540249604241293506854000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42843109541932177523872540249604241293506854000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16682115634811688874596422528471180540309149681 : Int) * 42843109541932177523872540249604241293506854000625 = (16682115634811688874596422528471180540309149681 : Int) * 42843109541932177523872540249604241293506854000625 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP1 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 1 q11EdgeS003G027082P04LogP1 q11EdgeS003G027082P04LogP2 q11EdgeS003G027082P04LogP1_exact hBridge19
theorem q11EdgeS003G027082P04LogP3_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P04LogP3 := by
  have hBridge1 : q11EdgeS003G027082P04LogP3 = N3.frac (2154649787545190259051656584032626028995991143765613158665097015360329) (280428065736548305786970339356136454421061111393555108256302110247025015625) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP2 = N3.frac (16682115634811688874596422528471180540309149681) (42843109541932177523872540249604241293506854000625) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (42843109541932177523872540249604241293506854000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280428065736548305786970339356136454421061111393555108256302110247025015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16682115634811688874596422528471180540309149681 : Int) * (129159264610834978517209 : Int) * (280428065736548305786970339356136454421061111393555108256302110247025015625 : Int) = (2154649787545190259051656584032626028995991143765613158665097015360329 : Int) * 42843109541932177523872540249604241293506854000625 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP2 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (2154649787545190259051656584032626028995991143765613158665097015360329) (280428065736548305786970339356136454421061111393555108256302110247025015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280428065736548305786970339356136454421061111393555108256302110247025015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280428065736548305786970339356136454421061111393555108256302110247025015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2154649787545190259051656584032626028995991143765613158665097015360329 : Int) * 280428065736548305786970339356136454421061111393555108256302110247025015625 = (2154649787545190259051656584032626028995991143765613158665097015360329 : Int) * 280428065736548305786970339356136454421061111393555108256302110247025015625 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP2 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 2 q11EdgeS003G027082P04LogP2 q11EdgeS003G027082P04LogP3 q11EdgeS003G027082P04LogP2_exact hBridge19
theorem q11EdgeS003G027082P04LogP4_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P04LogP4 := by
  have hBridge1 : q11EdgeS003G027082P04LogP4 = N3.frac (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761) (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP3 = N3.frac (2154649787545190259051656584032626028995991143765613158665097015360329) (280428065736548305786970339356136454421061111393555108256302110247025015625) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (280428065736548305786970339356136454421061111393555108256302110247025015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2154649787545190259051656584032626028995991143765613158665097015360329 : Int) * (129159264610834978517209 : Int) * (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 : Int) = (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761 : Int) * 280428065736548305786970339356136454421061111393555108256302110247025015625 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP3 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761) (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761 : Int) * 1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 = (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761 : Int) * 1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP3 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 3 q11EdgeS003G027082P04LogP3 q11EdgeS003G027082P04LogP4 q11EdgeS003G027082P04LogP3_exact hBridge19
theorem q11EdgeS003G027082P04LogP5_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P04LogP5 := by
  have hBridge1 : q11EdgeS003G027082P04LogP5 = N3.frac (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049) (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP4 = N3.frac (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761) (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278292982053228597286356530234501388957337396954208872303149887398110849363364389005262401761 : Int) * (129159264610834978517209 : Int) * (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 : Int) = (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049 : Int) * 1835532035221999998215727723807465123618768449211872416916650718390352803393906646594199567500390625 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP4 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049) (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049 : Int) * 12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 = (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049 : Int) * 12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP4 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 4 q11EdgeS003G027082P04LogP4 q11EdgeS003G027082P04LogP5 q11EdgeS003G027082P04LogP4_exact hBridge19
theorem q11EdgeS003G027082P04LogP6_exact : (q11EdgeS003G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P04LogP6 := by
  have hBridge1 : q11EdgeS003G027082P04LogP6 = N3.frac (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241) (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625) := rfl
  have hBridge2 : q11EdgeS003G027082P04LogP5 = N3.frac (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049) (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625) := rfl
  have hBridge3 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hInt4 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge8 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge10 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge9.trans hBridge8
  have hInt11 : (12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35944116908351302163232126693832707224534591001062320337281785600011659728754381071450898790712297240930357810405049 : Int) * (129159264610834978517209 : Int) * (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 : Int) = (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241 : Int) * 12014410338983096652011796004285044548228515901330707948385758339065346356159208637450488593473069027916929639298984384765625 * 6545464807172381209080025 := rfl
  have hBridge15 : (q11EdgeS003G027082P04LogP5 * (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241) (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241 : Int) * 78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 = (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241 : Int) * 78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 := rfl
  have hBridge19 : (q11EdgeS003G027082P04LogP5 * (q11EdgeS003G027082P04LogY ^ 2)) = q11EdgeS003G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04LogY ^ 2) 5 q11EdgeS003G027082P04LogP5 q11EdgeS003G027082P04LogP6 q11EdgeS003G027082P04LogP5_exact hBridge19
def q11EdgeS003G027082P04LogPositive : QI := ⟨((1073082774403 : Rat) / 1099511627776), ((536541387221 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082P04LogPositive_exact : logPos q11EdgeS003G027082P04LogArgument q11EdgeS003G027082P04LogK = q11EdgeS003G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P04LogArgument q11EdgeS003G027082P04LogK q11EdgeS003G027082P04LogDown q11EdgeS003G027082P04LogUp q11EdgeS003G027082P04LogY q11EdgeS003G027082P04LogH0 q11EdgeS003G027082P04LogP6 q11EdgeS003G027082P04LogPositive
    q11EdgeS003G027082P04LogDown_exact q11EdgeS003G027082P04LogUp_exact q11EdgeS003G027082P04LogY_exact q11EdgeS003G027082P04LogH0_exact q11EdgeS003G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04LogDown = N3.frac (1458898973979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P04LogUp = N3.frac (364724743495) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G027082P04LogY = N3.frac (359387346203) (2558410601755) := rfl
  have hBridge7 : q11EdgeS003G027082P04LogH0 = N3.frac (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012) (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125) := rfl
  have hBridge8 : q11EdgeS003G027082P04LogP6 = N3.frac (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241) (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1458898973979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458898973978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2558410601755 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558410601754 rfl
  have hInt15 : (0 : Int) * 2558410601755 ≤ (359387346203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359387346203 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359387346203 : Int) * (8381408584180218195729112123152222369053256726170568063054460071429268312496610949874282833159586083755053474298996777920378012 : Int) * (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) = (3012172188511572145652578434609112112215783608392900314906128375333990560050197110706669563887063852230658357218671517762052398967272888436 : Int) * 2558410601755 * 8325986364915285979844174630969535871922361519622180608231330528972285024818331585753188595276836836346432240034196178642578125 := rfl
  have hBridge21 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0) = N3.frac (3012172188511572145652578434609112112215783608392900314906128375333990560050197110706669563887063852230658357218671517762052398967272888436) (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3012172188511572145652578434609112112215783608392900314906128375333990560050197110706669563887063852230658357218671517762052398967272888436 : Int) * (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) = (6024344377023144291305156869218224224431567216785800629812256750667981120100394221413339127774127704461316714437343035524104797934545776872 : Int) * 1 * 21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) = N3.frac (6024344377023144291305156869218224224431567216785800629812256750667981120100394221413339127774127704461316714437343035524104797934545776872) (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201193154015888352867295650246912063354502568389322563862763054412078874353581151150212977193759408290634555022503052319255125451364541744499155850365662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359387346203 : Int) * (4642515706968533520377485780130902962712009984607781138162758885624218088093369514517728345779541217876816292187240027059181709765706988241 : Int) * (201193154015888352867295650246912063354502568389322563862763054412078874353581151150212977193759408290634555022503052319255125451364541744499155850365662841796875 : Int) = (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 2558410601755 * 78639900052741857884240195713725748273914234161085434413873252798331634371945274471364768617091501797107535971192163873075290515962295844531494140625 := rfl
  have hBridge31 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) = N3.frac (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923) (201193154015888352867295650246912063354502568389322563862763054412078874353581151150212977193759408290634555022503052319255125451364541744499155850365662841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2558410601755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (359387346203 : Int) * (359387346203 : Int) * (6545464807172381209080025 : Int) = (129159264610834978517209 : Int) * 2558410601755 * 2558410601755 := rfl
  have hBridge36 : (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) = N3.frac (129159264610834978517209) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082P04LogY ^ 2) = (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogY) := pow_two q11EdgeS003G027082P04LogY
  have hBridge38 : (q11EdgeS003G027082P04LogY ^ 2) = N3.frac (129159264610834978517209) (6545464807172381209080025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6545464807172381209080025 - (129159264610834978517209 : Int) * 1) * (6545464807172381209080025 : Int) = (6416305542561546230562816 : Int) * 1 * 6545464807172381209080025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2)) = N3.frac (6416305542561546230562816) (6545464807172381209080025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (201193154015888352867295650246912063354502568389322563862763054412078874353581151150212977193759408290634555022503052319255125451364541744499155850365662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6545464807172381209080025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (197223083045687468516312057344192649640927893962209019904217757579736557565861814206637318116620633910694596919609599888510290924421386667071183729459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6416305542561546230562816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 6545464807172381209080025 * (197223083045687468516312057344192649640927893962209019904217757579736557565861814206637318116620633910694596919609599888510290924421386667071183729459200000000000 : Int) = (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 201193154015888352867295650246912063354502568389322563862763054412078874353581151150212977193759408290634555022503052319255125451364541744499155850365662841796875 * (6416305542561546230562816 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))) = N3.frac (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923) (197223083045687468516312057344192649640927893962209019904217757579736557565861814206637318116620633910694596919609599888510290924421386667071183729459200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (197223083045687468516312057344192649640927893962209019904217757579736557565861814206637318116620633910694596919609599888510290924421386667071183729459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * (98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 : Int) = (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 1 * 197223083045687468516312057344192649640927893962209019904217757579736557565861814206637318116620633910694596919609599888510290924421386667071183729459200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2)))) = N3.frac (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923) (98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G027082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G027082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((364724743495 : Int) * 1099511627776 - (1458898973979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1458898973979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1458898973979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1458898973979 : Int) = (1 : Int) * 1099511627776 * (1458898973979 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) / q11EdgeS003G027082P04LogDown) = N3.frac (1) (1458898973979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6024344377023144291305156869218224224431567216785800629812256750667981120100394221413339127774127704461316714437343035524104797934545776872 : Int) * 98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 - (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375) * (22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000 : Int) = (6442339035713433092534169256412167352838284176082601620853771256333680138551037610844366804970697611894169195598468490028614105076477628116338144005131308459247379 : Int) * 21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 * 98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) = N3.frac (6442339035713433092534169256412167352838284176082601620853771256333680138551037610844366804970697611894169195598468490028614105076477628116338144005131308459247379) (22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6442339035713433092534169256412167352838284176082601620853771256333680138551037610844366804970697611894169195598468490028614105076477628116338144005131308459247379 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000) * (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Int) = (217106670922396069612904585019978944133031217619397187066341514934081488960091954763887406187078441968520416694361821564512425704657682586422297068674909461391501128124283 : Int) * 22779266091776902613634042623254251033527171752635141798937151000459572398857039540866610242469683216685225944214908787122938601770670160046721720752537600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogK : Rat) * L2.lo)) = N3.frac (217106670922396069612904585019978944133031217619397187066341514934081488960091954763887406187078441968520416694361821564512425704657682586422297068674909461391501128124283) (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6024344377023144291305156869218224224431567216785800629812256750667981120100394221413339127774127704461316714437343035524104797934545776872 : Int) * 98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 + (1668461399633165655915113837310614361719179532124229341068552802989445345786786541902788871585778473583603629407726435703777225097453603400024716998923 : Int) * 21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375) * (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) = (1288467807296852451832938357888989989135157602239372512939033042381470306706432272119572437465957214113359770078818673362996743674324541222272341755188545542549961 : Int) * 21301291786066841823291049618750075329157947544057239330150410244872286192062842821861938618952215281290026162873220447178679779845849609375 * 98611541522843734258156028672096324820463946981104509952108878789868278782930907103318659058310316955347298459804799944255145462210693333535591864729600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) = N3.frac (1288467807296852451832938357888989989135157602239372512939033042381470306706432272119572437465957214113359770078818673362996743674324541222272341755188545542549961) (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1458898973979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1288467807296852451832938357888989989135157602239372512939033042381470306706432272119572437465957214113359770078818673362996743674324541222272341755188545542549961 : Int) * 1458898973979 + (1 : Int) * 4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000) * (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) = (1288467807299975254233662343436972156830587399510797189458976188606965038098866100672674510116937408424034856429150990480795991929124103466467137411503425542549961 : Int) * 4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 * 1458898973979 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) / q11EdgeS003G027082P04LogDown)) = N3.frac (1288467807299975254233662343436972156830587399510797189458976188606965038098866100672674510116937408424034856429150990480795991929124103466467137411503425542549961) (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1288467807299975254233662343436972156830587399510797189458976188606965038098866100672674510116937408424034856429150990480795991929124103466467137411503425542549961 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000) * (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Int) = (217106670930076178779476086258889787237799644026571391924492265504919186164605920032632184683297645774837523108324283923809799537795942332546520522328781428320692023834757 : Int) * 4555853218355380522726808524650850206705434350527028359787430200091914479771407908173322048493936643337045188842981757424587720354134032009344344150507520000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) / q11EdgeS003G027082P04LogDown)) + ((q11EdgeS003G027082P04LogK : Rat) * L2.hi)) = N3.frac (217106670930076178779476086258889787237799644026571391924492265504919186164605920032632184683297645774837523108324283923809799537795942332546520522328781428320692023834757) (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1073082774403 : Int) * 222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 ≤ (217106670922396069612904585019978944133031217619397187066341514934081488960091954763887406187078441968520416694361821564512425704657682586422297068674909461391501128124283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152875726297060644104625521506016486191438996091170762452975115505380084690871027565484306829394948198102477078693183963695064684349995631352601785720831396070734962884608 rfl
  have hInt114 : (217106670922396069612904585019978944133031217619397187066341514934081488960091954763887406187078441968520416694361821564512425704657682586422297068674909461391501128124283 : Int) * 1099511627776 < ((1073082774403 : Int)+1) * 222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69578044130448170481644425986700809057849790555656794177270499733482927016717249200791183819723051964839182532780534660552382598566705150353665018503168603929265037115391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogK : Rat) * L2.lo))) = N3.frac (1073082774403) 1099511627776 := root129_rdn_cert (1073082774403 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1073082774442 : Int)-1) * 222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 < (217106670930076178779476086258889787237799644026571391924492265504919186164605920032632184683297645774837523108324283923809799537795942332546520522328781428320692023834757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144001781286135742113229288243237493200638451495542551841559385667140367364417211125553900957327646856396494674876747158128651858456802557439724468618353269333458715410431 rfl
  have hInt118 : (217106670930076178779476086258889787237799644026571391924492265504919186164605920032632184683297645774837523108324283923809799537795942332546520522328781428320692023834757 : Int) * 1099511627776 ≤ (1073082774442 : Int) * 222453770427508814586269947492717295249288786646827556630245615238863011707588276766275490649118000162941659611473718624247447282916700781706266804224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78451989141373072473040659249479802048650335151285004788686229571722644343171065640721589691790353306545164936596971466118795424459898224266542335605646730666541284589568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) / q11EdgeS003G027082P04LogDown)) + ((q11EdgeS003G027082P04LogK : Rat) * L2.hi))) = N3.frac (1073082774442) 1099511627776 := root129_rup_cert (1073082774442 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082P04LogPositive.lo = N3.frac (1073082774403) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G027082P04LogPositive.hi = N3.frac (536541387221) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1073082774403 : Int) * 1099511627776 = (1073082774403 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogK : Rat) * L2.lo))) = q11EdgeS003G027082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1073082774442 : Int) * 549755813888 = (536541387221 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P04LogY * q11EdgeS003G027082P04LogP6) / ((1 : Rat) - (q11EdgeS003G027082P04LogY ^ 2))))) + ((q11EdgeS003G027082P04LogUp - q11EdgeS003G027082P04LogDown) / q11EdgeS003G027082P04LogDown)) + ((q11EdgeS003G027082P04LogK : Rat) * L2.hi))) = q11EdgeS003G027082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082P04LogValue : QI := ⟨((1073082774403 : Rat) / 1099511627776), ((536541387221 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082P04LogValue_exact : logI q11EdgeS003G027082P04LogArgument = q11EdgeS003G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P04LogArgument q11EdgeS003G027082P04LogK q11EdgeS003G027082P04LogPositive q11EdgeS003G027082P04LogValue q11EdgeS003G027082P04LogK_exact q11EdgeS003G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04LogArgument = N3.frac (43906068237925436229270337492490441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (43906068237925436229270337492490441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43906068237925436229270337492490440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P04LogPositive.lo = N3.frac (1073082774403) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P04LogPositive.hi = N3.frac (536541387221) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G027082P04LogValue.lo = N3.frac (1073082774403) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P04LogValue.hi = N3.frac (536541387221) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1073082774403 : Int) * 1099511627776 = (1073082774403 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P04LogPositive.lo = q11EdgeS003G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (536541387221 : Int) * 549755813888 = (536541387221 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G027082P04LogPositive.hi = q11EdgeS003G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P04AtanMagnitude : Rat := ((203784324203154979 : Rat) / 48764920250000000)
def q11EdgeS003G027082P04AtanReduced : Rat := ((48764920250000000 : Rat) / 203784324203154979)
def q11EdgeS003G027082P04AtanRatio : Rat := ((-8724643203154979 : Rat) / 863902217062619916)
def q11EdgeS003G027082P04AtanDown : Rat := ((-11104088473 : Rat) / 1099511627776)
def q11EdgeS003G027082P04AtanUp : Rat := ((-1388011059 : Rat) / 137438953472)
def q11EdgeS003G027082P04AtanIndex : Nat := 1
theorem q11EdgeS003G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P04AtanArgument = q11EdgeS003G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P04AtanArgument = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (203784324203154979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203784324203154979 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P04AtanMagnitude = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203784324203154979 : Int) * 48764920250000000 = (203784324203154979 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082P04AtanArgument = q11EdgeS003G027082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P04AtanMagnitude = q11EdgeS003G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P04AtanMagnitude = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (203784324203154979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155019403953154978 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (203784324203154979 : Int) = (48764920250000000 : Int) * 1 * (203784324203154979 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P04AtanMagnitude) = N3.frac (48764920250000000) (203784324203154979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P04AtanReduced = N3.frac (48764920250000000) (203784324203154979) := rfl
  have hInt14 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 203784324203154979 = (48764920250000000 : Int) * 203784324203154979 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P04AtanMagnitude) = q11EdgeS003G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P04AtanIndex_exact : atIdx q11EdgeS003G027082P04AtanReduced = q11EdgeS003G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P04AtanReduced = N3.frac (48764920250000000) (203784324203154979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (203784324203154979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203784324203154978 rfl
  have hInt12 : (1 : Int) * 203784324203154979 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186335037796845021 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (203784324203154979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203784324203154978 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 203784324203154979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221233610609464936 rfl
  have hBridge25 : q11EdgeS003G027082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P04AtanIndex]
theorem q11EdgeS003G027082P04AtanRatio_exact : (q11EdgeS003G027082P04AtanReduced - (q11EdgeS003G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P04AtanReduced * ((q11EdgeS003G027082P04AtanIndex : Rat) / 4)) = q11EdgeS003G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P04AtanReduced = N3.frac (48764920250000000) (203784324203154979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (815137296812619916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 203784324203154979) * (815137296812619916 : Int) = (-8724643203154979 : Int) * 203784324203154979 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P04AtanReduced - ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8724643203154979) (815137296812619916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (203784324203154979 : Int) = (12191230062500000 : Int) * 203784324203154979 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P04AtanReduced * ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (203784324203154979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 203784324203154979 + (12191230062500000 : Int) * 1) * (203784324203154979 : Int) = (215975554265654979 : Int) * 1 * 203784324203154979 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P04AtanReduced * ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (215975554265654979) (203784324203154979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (815137296812619916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203784324203154979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (863902217062619916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215975554265654979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8724643203154979 : Int) * 203784324203154979 * (863902217062619916 : Int) = (-8724643203154979 : Int) * 815137296812619916 * (215975554265654979 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P04AtanReduced - ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P04AtanReduced * ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8724643203154979) (863902217062619916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P04AtanRatio = N3.frac (-8724643203154979) (863902217062619916) := rfl
  have hInt35 : (863902217062619916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (863902217062619916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8724643203154979 : Int) * 863902217062619916 = (-8724643203154979 : Int) * 863902217062619916 := rfl
  have hBridge38 : ((q11EdgeS003G027082P04AtanReduced - ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P04AtanReduced * ((q11EdgeS003G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P04AtanDown_exact : rdn q11EdgeS003G027082P04AtanRatio = q11EdgeS003G027082P04AtanDown := by
  have hBridge1 : q11EdgeS003G027082P04AtanRatio = N3.frac (-8724643203154979) (863902217062619916) := rfl
  have hInt2 : 0 < (863902217062619916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-11104088473 : Int) * 863902217062619916 ≤ (-8724643203154979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218436109346731564 rfl
  have hInt4 : (-8724643203154979 : Int) * 1099511627776 < ((-11104088473 : Int)+1) * 863902217062619916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645466107715888351 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P04AtanRatio) = N3.frac (-11104088473) 1099511627776 := root129_rdn_cert (-11104088473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11104088473 : Int) * 1099511627776 = (-11104088473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P04AtanRatio) = q11EdgeS003G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P04AtanUp_exact : rup q11EdgeS003G027082P04AtanRatio = q11EdgeS003G027082P04AtanUp := by
  have hBridge1 : q11EdgeS003G027082P04AtanRatio = N3.frac (-8724643203154979) (863902217062619916) := rfl
  have hInt2 : 0 < (863902217062619916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-11104088472 : Int)-1) * 863902217062619916 < (-8724643203154979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218436109346731563 rfl
  have hInt4 : (-8724643203154979 : Int) * 1099511627776 ≤ (-11104088472 : Int) * 863902217062619916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 645466107715888352 rfl
  have hBridge5 : (rup q11EdgeS003G027082P04AtanRatio) = N3.frac (-11104088472) 1099511627776 := root129_rup_cert (-11104088472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P04AtanUp = N3.frac (-1388011059) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11104088472 : Int) * 137438953472 = (-1388011059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P04AtanRatio) = q11EdgeS003G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P04AtanH0 : Rat := ((8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G027082P04AtanH1 : Rat := ((2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G027082P04AtanH2 : Rat := ((1224335821841840183403579292194904072199359269378007233903701890509671363413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G027082P04AtanH3 : Rat := ((144677185318245522655742443029829185013001656699999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G027082P04AtanH4 : Rat := ((13297074308733575018522375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P04AtanP1 : Rat := ((123300780816211471729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082P04AtanP2 : Rat := ((15203082549887422884468463822020166249441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082P04AtanP3 : Rat := ((1874551949214438536705902970455866866344622076353492733553489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082P04AtanP4 : Rat := ((231133719018691464138679010322663591354103551841236533216265479124620516632812481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082P04AtanP5 : Rat := ((28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082P04AtanP6 : Rat := ((3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082P04AtanH6_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 6 0 = q11EdgeS003G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P04AtanH5_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 5 1 = q11EdgeS003G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-123300780816211471729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH6)) = q11EdgeS003G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 5 0 q11EdgeS003G027082P04AtanH6 q11EdgeS003G027082P04AtanH5 q11EdgeS003G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_efd69f4509fc35c6 : q11EdgeS003G027082P04AtanH4 = N3.frac (13297074308733575018522375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanH4_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 4 2 = q11EdgeS003G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH4 = N3.frac (13297074308733575018522375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd69f4509fc35c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123300780816211471729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-123300780816211471729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH5) = N3.frac (-123300780816211471729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-123300780816211471729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297074308733575018522375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH5)) = N3.frac (13297074308733575018522375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297074308733575018522375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297074308733575018522375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH5)) = q11EdgeS003G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 4 1 q11EdgeS003G027082P04AtanH5 q11EdgeS003G027082P04AtanH4 q11EdgeS003G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6610ac57873ff63 : q11EdgeS003G027082P04AtanH3 = N3.frac (144677185318245522655742443029829185013001656699999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanH3_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 3 3 = q11EdgeS003G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH3 = N3.frac (144677185318245522655742443029829185013001656699999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6610ac57873ff63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH4 = N3.frac (13297074308733575018522375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd69f4509fc35c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123300780816211471729 : Int) * (13297074308733575018522375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1639539644838035203193629868976276133666436375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH4) = N3.frac (-1639539644838035203193629868976276133666436375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1639539644838035203193629868976276133666436375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677185318245522655742443029829185013001656699999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH4)) = N3.frac (144677185318245522655742443029829185013001656699999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677185318245522655742443029829185013001656699999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677185318245522655742443029829185013001656699999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH4)) = q11EdgeS003G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 3 2 q11EdgeS003G027082P04AtanH4 q11EdgeS003G027082P04AtanH3 q11EdgeS003G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b40418c4b9311e12 : q11EdgeS003G027082P04AtanH2 = N3.frac (1224335821841840183403579292194904072199359269378007233903701890509671363413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanH2_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 2 4 = q11EdgeS003G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH2 = N3.frac (1224335821841840183403579292194904072199359269378007233903701890509671363413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b40418c4b9311e12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH3 = N3.frac (144677185318245522655742443029829185013001656699999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6610ac57873ff63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-123300780816211471729 : Int) * (144677185318245522655742443029829185013001656699999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-17838809916031399529175163987691853817414231359340814914241397222828271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH3) = N3.frac (-17838809916031399529175163987691853817414231359340814914241397222828271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-17838809916031399529175163987691853817414231359340814914241397222828271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224335821841840183403579292194904072199359269378007233903701890509671363413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH3)) = N3.frac (1224335821841840183403579292194904072199359269378007233903701890509671363413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224335821841840183403579292194904072199359269378007233903701890509671363413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224335821841840183403579292194904072199359269378007233903701890509671363413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH3)) = q11EdgeS003G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 2 3 q11EdgeS003G027082P04AtanH3 q11EdgeS003G027082P04AtanH2 q11EdgeS003G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd478646134bf0d8 : q11EdgeS003G027082P04AtanH1 = N3.frac (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanH1_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 1 5 = q11EdgeS003G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH1 = N3.frac (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd478646134bf0d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH2 = N3.frac (1224335821841840183403579292194904072199359269378007233903701890509671363413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b40418c4b9311e12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-123300780816211471729 : Int) * (1224335821841840183403579292194904072199359269378007233903701890509671363413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-150961562814356874285067501084926318576108088898352709935810334797065942566664843579450734451077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH2) = N3.frac (-150961562814356874285067501084926318576108088898352709935810334797065942566664843579450734451077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-150961562814356874285067501084926318576108088898352709935810334797065942566664843579450734451077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH2)) = N3.frac (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH2)) = q11EdgeS003G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 1 4 q11EdgeS003G027082P04AtanH2 q11EdgeS003G027082P04AtanH1 q11EdgeS003G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2af3256467db729 : q11EdgeS003G027082P04AtanH0 = N3.frac (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanH0_exact : hsum (-q11EdgeS003G027082P04AtanDown ^ 2) 0 6 = q11EdgeS003G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge8 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (-123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P04AtanH0 = N3.frac (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2af3256467db729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P04AtanH1 = N3.frac (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd478646134bf0d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-123300780816211471729 : Int) * (2466914064925836788291965003124747766047547615233035596578897246699866717334073170432941759677294203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-304172430411849877711181256826619188202732595952946987246503565641853231336094944194842554460027365288525669535150086987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH1) = N3.frac (-304172430411849877711181256826619188202732595952946987246503565641853231336094944194842554460027365288525669535150086987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-304172430411849877711181256826619188202732595952946987246503565641853231336094944194842554460027365288525669535150086987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH1)) = N3.frac (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P04AtanDown ^ 2)) * q11EdgeS003G027082P04AtanH1)) = q11EdgeS003G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P04AtanDown ^ 2) 0 5 q11EdgeS003G027082P04AtanH1 q11EdgeS003G027082P04AtanH0 q11EdgeS003G027082P04AtanH1_exact hBridge33
theorem q11EdgeS003G027082P04AtanP0_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2684d660d14a0dcb : q11EdgeS003G027082P04AtanP1 = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP1_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP1 = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2684d660d14a0dcb
  have hBridge2 : q11EdgeS003G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP0 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123300780816211471729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (123300780816211471729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP0 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 0 q11EdgeS003G027082P04AtanP0 q11EdgeS003G027082P04AtanP1 q11EdgeS003G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_723e116219f2443f : q11EdgeS003G027082P04AtanP2 = N3.frac (15203082549887422884468463822020166249441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP2_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP2 = N3.frac (15203082549887422884468463822020166249441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_723e116219f2443f
  have hBridge2 : q11EdgeS003G027082P04AtanP1 = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2684d660d14a0dcb
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123300780816211471729 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15203082549887422884468463822020166249441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP1 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (15203082549887422884468463822020166249441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15203082549887422884468463822020166249441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15203082549887422884468463822020166249441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP1 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 1 q11EdgeS003G027082P04AtanP1 q11EdgeS003G027082P04AtanP2 q11EdgeS003G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ae27b5ae8b6a815 : q11EdgeS003G027082P04AtanP3 = N3.frac (1874551949214438536705902970455866866344622076353492733553489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP3_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP3 = N3.frac (1874551949214438536705902970455866866344622076353492733553489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ae27b5ae8b6a815
  have hBridge2 : q11EdgeS003G027082P04AtanP2 = N3.frac (15203082549887422884468463822020166249441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_723e116219f2443f
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15203082549887422884468463822020166249441 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1874551949214438536705902970455866866344622076353492733553489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP2 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (1874551949214438536705902970455866866344622076353492733553489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1874551949214438536705902970455866866344622076353492733553489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1874551949214438536705902970455866866344622076353492733553489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP2 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 2 q11EdgeS003G027082P04AtanP2 q11EdgeS003G027082P04AtanP3 q11EdgeS003G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5bf45e7e98b71169 : q11EdgeS003G027082P04AtanP4 = N3.frac (231133719018691464138679010322663591354103551841236533216265479124620516632812481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP4_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP4 = N3.frac (231133719018691464138679010322663591354103551841236533216265479124620516632812481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bf45e7e98b71169
  have hBridge2 : q11EdgeS003G027082P04AtanP3 = N3.frac (1874551949214438536705902970455866866344622076353492733553489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ae27b5ae8b6a815
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1874551949214438536705902970455866866344622076353492733553489 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (231133719018691464138679010322663591354103551841236533216265479124620516632812481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP3 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (231133719018691464138679010322663591354103551841236533216265479124620516632812481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231133719018691464138679010322663591354103551841236533216265479124620516632812481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (231133719018691464138679010322663591354103551841236533216265479124620516632812481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP3 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 3 q11EdgeS003G027082P04AtanP3 q11EdgeS003G027082P04AtanP4 q11EdgeS003G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f5ae276f7d257a1 : q11EdgeS003G027082P04AtanP5 = N3.frac (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP5_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP5 = N3.frac (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f5ae276f7d257a1
  have hBridge2 : q11EdgeS003G027082P04AtanP4 = N3.frac (231133719018691464138679010322663591354103551841236533216265479124620516632812481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bf45e7e98b71169
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231133719018691464138679010322663591354103551841236533216265479124620516632812481 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP4 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP4 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 4 q11EdgeS003G027082P04AtanP4 q11EdgeS003G027082P04AtanP5 q11EdgeS003G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f82f2fd041aa89c : q11EdgeS003G027082P04AtanP6 = N3.frac (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanP6_exact : (q11EdgeS003G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P04AtanP6 = N3.frac (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f82f2fd041aa89c
  have hBridge2 : q11EdgeS003G027082P04AtanP5 = N3.frac (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f5ae276f7d257a1
  have hBridge3 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11104088473 : Int) * (-11104088473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123300780816211471729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P04AtanDown ^ 2) = (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanDown) := pow_two q11EdgeS003G027082P04AtanDown
  have hBridge10 : (q11EdgeS003G027082P04AtanDown ^ 2) = N3.frac (123300780816211471729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28498968027959485074084467746813492860944657205292400741863360790789267462312590980531378609489849649 : Int) * (123300780816211471729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P04AtanP5 * (q11EdgeS003G027082P04AtanDown ^ 2)) = N3.frac (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P04AtanP5 * (q11EdgeS003G027082P04AtanDown ^ 2)) = q11EdgeS003G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P04AtanDown ^ 2) 5 q11EdgeS003G027082P04AtanP5 q11EdgeS003G027082P04AtanP6 q11EdgeS003G027082P04AtanP5_exact hBridge19
def q11EdgeS003G027082P04AtanSeries : QI := ⟨((-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417 : Rat) / (45045 * 2 ^ 520)), ((-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G027082P04AtanShifted : QI := ⟨((3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P04AtanPositive : QI := ⟨((19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P04AtanValue : QI := ⟨((1468855648499 : Rat) / 1099511627776), ((1468855648501 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_069cb1a3f5148549 : q11EdgeS003G027082P04AtanSeries.lo = N3.frac (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8de32df815ccf790 : q11EdgeS003G027082P04AtanSeries.hi = N3.frac (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanSeries_exact : atser q11EdgeS003G027082P04AtanRatio = q11EdgeS003G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P04AtanRatio q11EdgeS003G027082P04AtanDown q11EdgeS003G027082P04AtanUp q11EdgeS003G027082P04AtanH0 q11EdgeS003G027082P04AtanP6 q11EdgeS003G027082P04AtanSeries
    q11EdgeS003G027082P04AtanDown_exact q11EdgeS003G027082P04AtanUp_exact q11EdgeS003G027082P04AtanH0_exact q11EdgeS003G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04AtanDown = N3.frac (-11104088473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P04AtanUp = N3.frac (-1388011059) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G027082P04AtanH0 = N3.frac (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2af3256467db729
  have hBridge7 : q11EdgeS003G027082P04AtanP6 = N3.frac (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f82f2fd041aa89c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11104088473 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11104088472 rfl
  have hBridge11 : q11EdgeS003G027082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11104088473 : Int) * (8947191655140726413280048749733609525364227839557306524970988166847702157057018644447526306561217558560115965216034914460853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-99350407723569931358549623442795035351279923479773980806858036362912970268714076333555862314050680160852586166898642248430298807047469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) = N3.frac (-99350407723569931358549623442795035351279923479773980806858036362912970268714076333555862314050680160852586166898642248430298807047469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082P04AtanDown) = N3.frac (11104088473) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11104088473) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11104088473 : Int) * (3513945010303650954891500792170438201165181328351846542295445536221678626603984334632456723092141585121445967897224073121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) = N3.frac (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat)) = N3.frac (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-99350407723569931358549623442795035351279923479773980806858036362912970268714076333555862314050680160852586166898642248430298807047469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) - (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat))) = N3.frac (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-99350407723569931358549623442795035351279923479773980806858036362912970268714076333555862314050680160852586166898642248430298807047469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (39019156283668636798026156912010131480917145157106567278567763739158445610383773586064837390558802292230996477219893879041005234233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1561394550121436731704487335011660163625760679599690144988536944222484928365924242149457004339526014569061418366027443428315531972327232288286869351056936473727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) + (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat))) = N3.frac (-1561394550121436731704487335011660163625760679599690144988536944222484928365924242149457004339526014569061418366027443428315531972327232288286869351056936473727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1388011059 : Int) * 1099511627776 - (-11104088473 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G027082P04AtanUp - q11EdgeS003G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1561394550121436731704487335011660163625760679599690144988536944222484928365924242149457004339526014569061418366027443428315531972327232288286869351056936473727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) + (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P04AtanUp - q11EdgeS003G027082P04AtanDown)) = N3.frac (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082P04AtanSeries.lo = N3.frac (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069cb1a3f5148549
  have hBridge53 : q11EdgeS003G027082P04AtanSeries.hi = N3.frac (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de32df815ccf790
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) - (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat))) = q11EdgeS003G027082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082P04AtanDown * q11EdgeS003G027082P04AtanH0) + (((-q11EdgeS003G027082P04AtanDown) * q11EdgeS003G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P04AtanUp - q11EdgeS003G027082P04AtanDown)) = q11EdgeS003G027082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_119a82becaf691ee : q11EdgeS003G027082P04AtanShifted.lo = N3.frac (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf84e19fd9528f9 : q11EdgeS003G027082P04AtanShifted.hi = N3.frac (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanShifted_exact : atanS q11EdgeS003G027082P04AtanReduced = q11EdgeS003G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P04AtanReduced q11EdgeS003G027082P04AtanRatio q11EdgeS003G027082P04AtanIndex q11EdgeS003G027082P04AtanSeries q11EdgeS003G027082P04AtanShifted
    q11EdgeS003G027082P04AtanIndex_exact q11EdgeS003G027082P04AtanRatio_exact q11EdgeS003G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P04AtanSeries.lo = N3.frac (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069cb1a3f5148549
  have hBridge9 : q11EdgeS003G027082P04AtanSeries.hi = N3.frac (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de32df815ccf790
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1561394550121436731704487605414413209449413689920957545218748106978300867114435482624059716707554094528612369795350560000815417133132819422151451105223209708417 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P04AtanSeries.lo) = N3.frac (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1561394549980817568255503464949076116409727503357244541652193318732034203119599372174320661981206826156566422525133039315951770644001778223813328539435095495807 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P04AtanSeries.hi) = N3.frac (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P04AtanShifted.lo = N3.frac (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_119a82becaf691ee
  have hBridge21 : q11EdgeS003G027082P04AtanShifted.hi = N3.frac (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf84e19fd9528f9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P04AtanSeries.lo) = q11EdgeS003G027082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P04AtanSeries.hi) = q11EdgeS003G027082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2f269e21608526db : q11EdgeS003G027082P04AtanPositive.lo = N3.frac (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ada6d34928da2478 : q11EdgeS003G027082P04AtanPositive.hi = N3.frac (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P04AtanPositive_exact : atanP q11EdgeS003G027082P04AtanMagnitude = q11EdgeS003G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P04AtanMagnitude q11EdgeS003G027082P04AtanReduced q11EdgeS003G027082P04AtanShifted q11EdgeS003G027082P04AtanPositive
    q11EdgeS003G027082P04AtanReduced_exact q11EdgeS003G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04AtanMagnitude = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (203784324203154979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155019403953154978 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P04AtanShifted.lo = N3.frac (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_119a82becaf691ee
  have hBridge24 : q11EdgeS003G027082P04AtanShifted.hi = N3.frac (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf84e19fd9528f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3463301258403159920861559553770734606330844513929640376163769126608038667365875772749226923942074307288076633973764514737345120581165450035724651766348851030770315056659098033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P04AtanShifted.hi) = N3.frac (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3463301258389749432374486709163770456126086260063603545162634587829617088371028502072733103043780365290557460706036401456684876704158891002462372015979268813253664179243128399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P04AtanShifted.lo) = N3.frac (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P04AtanPositive.lo = N3.frac (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f269e21608526db
  have hBridge46 : q11EdgeS003G027082P04AtanPositive.hi = N3.frac (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ada6d34928da2478
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P04AtanShifted.hi) = q11EdgeS003G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P04AtanShifted.lo) = q11EdgeS003G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P04AtanValue_exact : atanI q11EdgeS003G027082P04AtanArgument = q11EdgeS003G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P04AtanArgument q11EdgeS003G027082P04AtanMagnitude q11EdgeS003G027082P04AtanPositive q11EdgeS003G027082P04AtanValue
    q11EdgeS003G027082P04AtanMagnitude_exact q11EdgeS003G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04AtanArgument = N3.frac (203784324203154979) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (203784324203154979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203784324203154979 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P04AtanPositive.lo = N3.frac (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f269e21608526db
  have hBridge10 : q11EdgeS003G027082P04AtanPositive.hi = N3.frac (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ada6d34928da2478
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1468855648499 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6746763773073835801225805499618454593406324450902848486901401275295386548040385837192684593915486312570495223610593940651202732396411405681281558170649820872957197164899991552 rfl
  have hInt13 : (19698071720057337009111409074094663850598588300002286181724013200064578486818825879859379023757813044198600192024088579672884094878566645371379120212266093112714604675486914127 : Int) * 1099511627776 < ((1468855648499 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7998224220194335252248607489741465787753539645498136857326084692293648137864470695279005536966548963315673845042000399209816399714529347327436794355694371127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P04AtanPositive.lo) = N3.frac (1468855648499) 1099511627776 := root129_rdn_cert (1468855648499 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1468855648501 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6746763886559864405120560673049128452550082583642122255275154107504458267478212549548841617453961272273754501701342853801581949506283326330001779019657562013317128443444330495 rfl
  have hInt17 : (19698071720070747497672206858667968856070718618815122614630947059325004992534810580373818018085631268858477815946226869332975184098836176103946495623190379095274847315534604721 : Int) * 1099511627776 ≤ (1468855648501 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7998224106708306648353852316310791928609781512758863088952331860084576418426643982922848513428074003612414566951251486059437182604657426678716573506686629986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G027082P04AtanPositive.hi) = N3.frac (1468855648501) 1099511627776 := root129_rup_cert (1468855648501 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P04AtanValue.lo = N3.frac (1468855648499) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082P04AtanValue.hi = N3.frac (1468855648501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1468855648499 : Int) * 1099511627776 = (1468855648499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P04AtanPositive.lo) = q11EdgeS003G027082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1468855648501 : Int) * 1099511627776 = (1468855648501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P04AtanPositive.hi) = q11EdgeS003G027082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P04 : EV := ⟨⟨((-167521746579 : Rat) / 549755813888), ((-335043493125 : Rat) / 1099511627776)⟩, ⟨((1073082774403 : Rat) / 2199023255552), ((536541387221 : Rat) / 1099511627776)⟩, ⟨((1468855648499 : Rat) / 1099511627776), ((1468855648501 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082P04AtU_exact : edge q11EdgeS003G027082P04U q11EdgeS003G027082Y = q11EdgeS003G027082P04 := by
  refine q11Edge082_exact q11EdgeS003G027082P04U q11EdgeS003G027082Y q11EdgeS003G027082P04LogArgument q11EdgeS003G027082P04AtanArgument q11EdgeS003G027082P04LogValue q11EdgeS003G027082P04AtanValue q11EdgeS003G027082P04
    q11EdgeS003G027082P04LogArgument_exact q11EdgeS003G027082P04AtanArgument_exact q11EdgeS003G027082P04LogValue_exact q11EdgeS003G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P04U = N3.frac (203784324203154979) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (203784324203154979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203784324203154979 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P04LogValue.lo = N3.frac (1073082774403) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P04LogValue.hi = N3.frac (536541387221) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1073082774403 : Int) * (2199023255552 : Int) = (1073082774403 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) = N3.frac (1073082774403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (536541387221 : Int) * (1099511627776 : Int) = (536541387221 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) = N3.frac (536541387221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P04AtanValue.lo = N3.frac (1468855648499) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082P04AtanValue.hi = N3.frac (1468855648501) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1073082774403 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1125940481149 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1125940481149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203784324203154979 : Int) * (-1125940481149 : Int) * (282855353091917695900712960000 : Int) = (-229449020043924123079074990871 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (-229449020043924123079074990871) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1468855648499 : Int) * (1767845956824485599379456 : Int) = (895357856972697090059375 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.lo) = N3.frac (895357856972697090059375) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-229449020043924123079074990871 : Int) * 1767845956824485599379456 + (895357856972697090059375 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (-86191762928292588669574990871 : Int) * 282855353091917695900712960000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.lo)) = N3.frac (-86191762928292588669574990871) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((536541387221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-562970240555 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-562970240555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (203784324203154979 : Int) * (-562970240555 : Int) * (28285535309191769590071296000 : Int) = (-22944902003597653443515194669 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (-22944902003597653443515194669) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1468855648501 : Int) * (1767845956824485599379456 : Int) = (895357856973916213065625 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.hi) = N3.frac (895357856973916213065625) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-22944902003597653443515194669 : Int) * 1767845956824485599379456 + (895357856973916213065625 : Int) * 28285535309191769590071296000) * (28285535309191769590071296000 : Int) = (-8619176292014994034465194669 : Int) * 28285535309191769590071296000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.hi)) = N3.frac (-8619176292014994034465194669) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-335043493158 : Int) * 282855353091917695900712960000 ≤ (-86191762928292588669574990871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185524159128434842408377647104 rfl
  have hInt80 : (-86191762928292588669574990871 : Int) * 1099511627776 < ((-335043493158 : Int)+1) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97331193963482853492335312895 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.lo))) = N3.frac (-335043493158) 1099511627776 := root129_rdn_cert (-335043493158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28285535309191769590071296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-335043493125 : Int)-1) * 28285535309191769590071296000 < (-8619176292014994034465194669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8708937433072463097003769855 rfl
  have hInt84 : (-8619176292014994034465194669 : Int) * 1099511627776 ≤ (-335043493125 : Int) * 28285535309191769590071296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19576597876119306493067526144 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.hi))) = N3.frac (-335043493125) 1099511627776 := root129_rup_cert (-335043493125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P04.g.lo = N3.frac (-167521746579) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-335043493158 : Int) * 549755813888 = (-167521746579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.lo))) = q11EdgeS003G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P04.g.hi = N3.frac (-335043493125) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-335043493125 : Int) * 1099511627776 = (-335043493125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P04AtanValue.hi))) = q11EdgeS003G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P04.l.lo = N3.frac (1073082774403) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1073082774403 : Int) * 2199023255552 = (1073082774403 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.lo) = q11EdgeS003G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P04.l.hi = N3.frac (536541387221) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (536541387221 : Int) * 1099511627776 = (536541387221 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P04LogValue.hi) = q11EdgeS003G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P04.a.lo = N3.frac (1468855648499) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1468855648499 : Int) * 1099511627776 = (1468855648499 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082P04AtanValue.lo = q11EdgeS003G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P04.a.hi = N3.frac (1468855648501) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1468855648501 : Int) * 1099511627776 = (1468855648501 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082P04AtanValue.hi = q11EdgeS003G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P04_exact : edge (q11EdgeS003G027082X - pinnedEdge 4) q11EdgeS003G027082Y = q11EdgeS003G027082P04 := by
  rw [q11EdgeS003G027082P04U_exact]
  exact q11EdgeS003G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
