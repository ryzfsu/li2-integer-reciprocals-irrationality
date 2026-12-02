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
def q11EdgeS003G027082P00U : Rat := ((268098185454457479 : Rat) / 128627722502605000)
def q11EdgeS003G027082P00LogArgument : Rat := ((74254654490961535828182830219035441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082P00AtanArgument : Rat := ((268098185454457479 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082P00U_exact : q11EdgeS003G027082X - pinnedEdge 0 = q11EdgeS003G027082P00U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (8 : Int) * 128627722502605000) * (128627722502605000 : Int) = (268098185454457479 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 0) = N3.frac (268098185454457479) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P00U = N3.frac (268098185454457479) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (268098185454457479 : Int) * 128627722502605000 = (268098185454457479 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 0) = q11EdgeS003G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P00LogArgument_exact : q11EdgeS003G027082P00U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P00LogArgument := by
  have hBridge1 : q11EdgeS003G027082P00U = N3.frac (268098185454457479) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268098185454457479 : Int) * (268098185454457479 : Int) * (16545090996207156684231786025000000 : Int) = (71876637043972675765682830219035441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082P00U * q11EdgeS003G027082P00U) = N3.frac (71876637043972675765682830219035441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00U ^ 2) = (q11EdgeS003G027082P00U * q11EdgeS003G027082P00U) := pow_two q11EdgeS003G027082P00U
  have hBridge8 : (q11EdgeS003G027082P00U ^ 2) = N3.frac (71876637043972675765682830219035441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((71876637043972675765682830219035441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P00U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P00LogArgument = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 = (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P00U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P00AtanArgument_exact : q11EdgeS003G027082P00U / q11EdgeS003G027082Y = q11EdgeS003G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P00U = N3.frac (268098185454457479) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (268098185454457479 : Int) * 25725544500521 * (48764920250000000 : Int) = (268098185454457479 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P00U / q11EdgeS003G027082Y) = N3.frac (268098185454457479) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P00AtanArgument = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268098185454457479 : Int) * 48764920250000000 = (268098185454457479 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P00U / q11EdgeS003G027082Y) = q11EdgeS003G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P00LogK : Int := 2
def q11EdgeS003G027082P00LogDown : Rat := ((1233656799591 : Rat) / 1099511627776)
def q11EdgeS003G027082P00LogUp : Rat := ((154207099949 : Rat) / 137438953472)
def q11EdgeS003G027082P00LogY : Rat := ((134145171815 : Rat) / 2333168427367)
theorem q11EdgeS003G027082P00LogK_exact : logRed q11EdgeS003G027082P00LogArgument = q11EdgeS003G027082P00LogK := by
  have hBridge1 : q11EdgeS003G027082P00LogArgument = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7488724897234608718764465953334161 : Int) * 74254654490961535828182830219035441 + (-33609526834847446495155355347622135 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P00LogArgument.num = (74254654490961535828182830219035441 : Int) ∧ q11EdgeS003G027082P00LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (7488724897234608718764465953334161) (-33609526834847446495155355347622135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 74254654490961535828182830219035441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74254654490961535828182830219035441 : Nat) < 2 ^ (115 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74254654490961535828182830219035441 = 115 := N3.log2 hInt5 hInt6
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
  have hInt21 : (74254654490961535828182830219035441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P00LogArgument / pow2z (2 : Int)) = N3.frac (74254654490961535828182830219035441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (74254654490961535828182830219035441 : Int) * 3 ≤ (4 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41957492466429899463160085742893677 rfl
  have hBridge42 : (q11EdgeS003G027082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66180363984828626736927144100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66180363984828626736927144099999999 rfl
  have hInt45 : (2 : Int) * 66180363984828626736927144100000000 ≤ (74254654490961535828182830219035441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90403235503227354010694202457106323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 113 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74254654490961535828182830219035441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G027082P00LogDown_exact : rdn (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK) = q11EdgeS003G027082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogArgument = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66180363984828626736927144100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74254654490961535828182830219035441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK) = N3.frac (74254654490961535828182830219035441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66180363984828626736927144100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1233656799591 : Int) * 66180363984828626736927144100000000 ≤ (74254654490961535828182830219035441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10423598973173822124622291444009216 rfl
  have hInt18 : (74254654490961535828182830219035441 : Int) * 1099511627776 < ((1233656799591 : Int)+1) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55756765011654804612304852655990783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK)) = N3.frac (1233656799591) 1099511627776 := root129_rdn_cert (1233656799591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P00LogDown = N3.frac (1233656799591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1233656799591 : Int) * 1099511627776 = (1233656799591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK)) = q11EdgeS003G027082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P00LogUp_exact : rup (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK) = q11EdgeS003G027082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogArgument = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66180363984828626736927144100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74254654490961535828182830219035441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (74254654490961535828182830219035441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK) = N3.frac (74254654490961535828182830219035441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66180363984828626736927144100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1233656799592 : Int)-1) * 66180363984828626736927144100000000 < (74254654490961535828182830219035441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10423598973173822124622291444009215 rfl
  have hInt18 : (74254654490961535828182830219035441 : Int) * 1099511627776 ≤ (1233656799592 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55756765011654804612304852655990784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK)) = N3.frac (1233656799592) 1099511627776 := root129_rup_cert (1233656799592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P00LogUp = N3.frac (154207099949) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1233656799592 : Int) * 137438953472 = (154207099949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P00LogArgument / pow2z q11EdgeS003G027082P00LogK)) = q11EdgeS003G027082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P00LogY_exact : logCoordinate q11EdgeS003G027082P00LogDown = q11EdgeS003G027082P00LogY := by
  have hBridge1 : q11EdgeS003G027082P00LogDown = N3.frac (1233656799591) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1233656799591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (134145171815 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P00LogDown - (1 : Rat)) = N3.frac (134145171815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1233656799591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2333168427367 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P00LogDown + (1 : Rat)) = N3.frac (2333168427367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134145171815 : Int) * 1099511627776 * (2333168427367 : Int) = (134145171815 : Int) * 1099511627776 * (2333168427367 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P00LogDown - (1 : Rat)) / (q11EdgeS003G027082P00LogDown + (1 : Rat))) = N3.frac (134145171815) (2333168427367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P00LogDown = ((q11EdgeS003G027082P00LogDown - (1 : Rat)) / (q11EdgeS003G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P00LogDown = N3.frac (134145171815) (2333168427367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt23 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134145171815 : Int) * 2333168427367 = (134145171815 : Int) * 2333168427367 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P00LogDown = q11EdgeS003G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P00LogH0 : Rat := ((3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132 : Rat) / 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157)
def q11EdgeS003G027082P00LogH1 : Rat := ((203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511 : Rat) / 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813)
def q11EdgeS003G027082P00LogH2 : Rat := ((112056397927177261390993281270811836798298059038602405620538026442428269245792 : Rat) / 558958782487130897752750703698793447332841821361574177899592998981237978634585)
def q11EdgeS003G027082P00LogH3 : Rat := ((2941289264108098493688189299122451105022378391249679 : Rat) / 20536082395841378999706280904919560029501247451589653)
def q11EdgeS003G027082P00LogH4 : Rat := ((60042378359175682333627604 : Rat) / 538923816135757795500716211)
def q11EdgeS003G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P00LogP1 : Rat := ((17994927121275870394225 : Rat) / 5443674910462199954552689)
def q11EdgeS003G027082P00LogP2 : Rat := ((323817402100029883918916933026859856913350625 : Rat) / 29633596530795640692216855562654487777058077130721)
def q11EdgeS003G027082P00LogP3 : Rat := ((5827070551390921747417250670032173662885380260035313753584400140625 : Rat) / 161315665941451918543362396449868238768496918141868449610272149778135058769)
def q11EdgeS003G027082P00LogP4 : Rat := ((104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625 : Rat) / 878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841)
def q11EdgeS003G027082P00LogP5 : Rat := ((1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625 : Rat) / 4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449)
def q11EdgeS003G027082P00LogP6 : Rat := ((33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625 : Rat) / 26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361)
theorem q11EdgeS003G027082P00LogH6_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 6 0 = q11EdgeS003G027082P00LogH6 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P00LogH5_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 5 1 = q11EdgeS003G027082P00LogH5 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5443674910462199954552689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH6)) = q11EdgeS003G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 5 0 q11EdgeS003G027082P00LogH6 q11EdgeS003G027082P00LogH5 q11EdgeS003G027082P00LogH6_exact hBridge32
theorem q11EdgeS003G027082P00LogH4_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 4 2 = q11EdgeS003G027082P00LogH4 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH4 = N3.frac (60042378359175682333627604) (538923816135757795500716211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59880424015084199500079579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (1 : Int) * (59880424015084199500079579 : Int) = (17994927121275870394225 : Int) * 5443674910462199954552689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH5) = N3.frac (17994927121275870394225) (59880424015084199500079579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59880424015084199500079579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (538923816135757795500716211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59880424015084199500079579 + (17994927121275870394225 : Int) * 9) * (538923816135757795500716211 : Int) = (60042378359175682333627604 : Int) * 9 * 59880424015084199500079579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH5)) = N3.frac (60042378359175682333627604) (538923816135757795500716211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538923816135757795500716211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538923816135757795500716211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60042378359175682333627604 : Int) * 538923816135757795500716211 = (60042378359175682333627604 : Int) * 538923816135757795500716211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH5)) = q11EdgeS003G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 4 1 q11EdgeS003G027082P00LogH5 q11EdgeS003G027082P00LogH4 q11EdgeS003G027082P00LogH5_exact hBridge32
theorem q11EdgeS003G027082P00LogH3_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 3 3 = q11EdgeS003G027082P00LogH3 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH3 = N3.frac (2941289264108098493688189299122451105022378391249679) (20536082395841378999706280904919560029501247451589653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH4 = N3.frac (60042378359175682333627604) (538923816135757795500716211) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538923816135757795500716211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2933726056548768428529468700702794289928749635941379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (60042378359175682333627604 : Int) * (2933726056548768428529468700702794289928749635941379 : Int) = (1080458222761437879817228345665259299089822186900 : Int) * 5443674910462199954552689 * 538923816135757795500716211 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH4) = N3.frac (1080458222761437879817228345665259299089822186900) (2933726056548768428529468700702794289928749635941379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2933726056548768428529468700702794289928749635941379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20536082395841378999706280904919560029501247451589653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2933726056548768428529468700702794289928749635941379 + (1080458222761437879817228345665259299089822186900 : Int) * 7) * (20536082395841378999706280904919560029501247451589653 : Int) = (2941289264108098493688189299122451105022378391249679 : Int) * 7 * 2933726056548768428529468700702794289928749635941379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH4)) = N3.frac (2941289264108098493688189299122451105022378391249679) (20536082395841378999706280904919560029501247451589653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20536082395841378999706280904919560029501247451589653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20536082395841378999706280904919560029501247451589653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2941289264108098493688189299122451105022378391249679 : Int) * 20536082395841378999706280904919560029501247451589653 = (2941289264108098493688189299122451105022378391249679 : Int) * 20536082395841378999706280904919560029501247451589653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH4)) = q11EdgeS003G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 3 2 q11EdgeS003G027082P00LogH4 q11EdgeS003G027082P00LogH3 q11EdgeS003G027082P00LogH4_exact hBridge32
theorem q11EdgeS003G027082P00LogH2_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 2 4 = q11EdgeS003G027082P00LogH2 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH2 = N3.frac (112056397927177261390993281270811836798298059038602405620538026442428269245792) (558958782487130897752750703698793447332841821361574177899592998981237978634585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH3 = N3.frac (2941289264108098493688189299122451105022378391249679) (20536082395841378999706280904919560029501247451589653) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20536082395841378999706280904919560029501247451589653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111791756497426179550550140739758689466568364272314835579918599796247595726917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (2941289264108098493688189299122451105022378391249679 : Int) * (111791756497426179550550140739758689466568364272314835579918599796247595726917 : Int) = (52928285950216368088628106210629466345938953257514008123885329236134703775 : Int) * 5443674910462199954552689 * 20536082395841378999706280904919560029501247451589653 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH3) = N3.frac (52928285950216368088628106210629466345938953257514008123885329236134703775) (111791756497426179550550140739758689466568364272314835579918599796247595726917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111791756497426179550550140739758689466568364272314835579918599796247595726917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558958782487130897752750703698793447332841821361574177899592998981237978634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111791756497426179550550140739758689466568364272314835579918599796247595726917 + (52928285950216368088628106210629466345938953257514008123885329236134703775 : Int) * 5) * (558958782487130897752750703698793447332841821361574177899592998981237978634585 : Int) = (112056397927177261390993281270811836798298059038602405620538026442428269245792 : Int) * 5 * 111791756497426179550550140739758689466568364272314835579918599796247595726917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH3)) = N3.frac (112056397927177261390993281270811836798298059038602405620538026442428269245792) (558958782487130897752750703698793447332841821361574177899592998981237978634585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558958782487130897752750703698793447332841821361574177899592998981237978634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558958782487130897752750703698793447332841821361574177899592998981237978634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112056397927177261390993281270811836798298059038602405620538026442428269245792 : Int) * 558958782487130897752750703698793447332841821361574177899592998981237978634585 = (112056397927177261390993281270811836798298059038602405620538026442428269245792 : Int) * 558958782487130897752750703698793447332841821361574177899592998981237978634585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH3)) = q11EdgeS003G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 2 3 q11EdgeS003G027082P00LogH3 q11EdgeS003G027082P00LogH2 q11EdgeS003G027082P00LogH3_exact hBridge32
theorem q11EdgeS003G027082P00LogH1_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 1 5 = q11EdgeS003G027082P00LogH1 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH1 = N3.frac (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511) (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH2 = N3.frac (112056397927177261390993281270811836798298059038602405620538026442428269245792) (558958782487130897752750703698793447332841821361574177899592998981237978634585) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558958782487130897752750703698793447332841821361574177899592998981237978634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (112056397927177261390993281270811836798298059038602405620538026442428269245792 : Int) * (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) = (403289342834448665330179009242060491211604943927749692438578827354447757691893767365590616492470240 : Int) * 5443674910462199954552689 * 558958782487130897752750703698793447332841821361574177899592998981237978634585 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH2) = N3.frac (403289342834448665330179009242060491211604943927749692438578827354447757691893767365590616492470240) (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 + (403289342834448665330179009242060491211604943927749692438578827354447757691893767365590616492470240 : Int) * 3) * (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) = (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511 : Int) * 3 * 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH2)) = N3.frac (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511) (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511 : Int) * 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 = (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511 : Int) * 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH2)) = q11EdgeS003G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 1 4 q11EdgeS003G027082P00LogH2 q11EdgeS003G027082P00LogH1 q11EdgeS003G027082P00LogH2_exact hBridge32
theorem q11EdgeS003G027082P00LogH0_exact : hsum (q11EdgeS003G027082P00LogY ^ 2) 0 6 = q11EdgeS003G027082P00LogH0 := by
  have hBridge1 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt2 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge6 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge8 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P00LogH0 = N3.frac (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132) (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P00LogH1 = N3.frac (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511) (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813) := rfl
  have hInt19 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17994927121275870394225 : Int) * (203255949356680621321650356761061797417166100732862866657200427065028282196972214991648897748669813511 : Int) * (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) = (3657575995639206914033700987500378279546456029222672674174943515362845355687604487557118812658411905327818388253636801373975 : Int) * 5443674910462199954552689 * 608557980041538517968960533255459210777863487366805350894285544713021503317840963672849921396532029813 := rfl
  have hBridge23 : ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH1) = N3.frac (3657575995639206914033700987500378279546456029222672674174943515362845355687604487557118812658411905327818388253636801373975) (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 + (3657575995639206914033700987500378279546456029222672674174943515362845355687604487557118812658411905327818388253636801373975 : Int) * 1) * (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) = (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132 : Int) * 1 * 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH1)) = N3.frac (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132) (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132 : Int) * 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 = (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132 : Int) * 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P00LogY ^ 2) * q11EdgeS003G027082P00LogH1)) = q11EdgeS003G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 0 5 q11EdgeS003G027082P00LogH1 q11EdgeS003G027082P00LogH0 q11EdgeS003G027082P00LogH1_exact hBridge32
theorem q11EdgeS003G027082P00LogP0_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P00LogP0 := by
  have hBridge1 : q11EdgeS003G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P00LogP1_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P00LogP1 := by
  have hBridge1 : q11EdgeS003G027082P00LogP1 = N3.frac (17994927121275870394225) (5443674910462199954552689) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17994927121275870394225 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 1 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP0 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17994927121275870394225 : Int) * 5443674910462199954552689 = (17994927121275870394225 : Int) * 5443674910462199954552689 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP0 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 0 q11EdgeS003G027082P00LogP0 q11EdgeS003G027082P00LogP1 q11EdgeS003G027082P00LogP0_exact hBridge19
theorem q11EdgeS003G027082P00LogP2_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P00LogP2 := by
  have hBridge1 : q11EdgeS003G027082P00LogP2 = N3.frac (323817402100029883918916933026859856913350625) (29633596530795640692216855562654487777058077130721) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP1 = N3.frac (17994927121275870394225) (5443674910462199954552689) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29633596530795640692216855562654487777058077130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17994927121275870394225 : Int) * (17994927121275870394225 : Int) * (29633596530795640692216855562654487777058077130721 : Int) = (323817402100029883918916933026859856913350625 : Int) * 5443674910462199954552689 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP1 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (323817402100029883918916933026859856913350625) (29633596530795640692216855562654487777058077130721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29633596530795640692216855562654487777058077130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29633596530795640692216855562654487777058077130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323817402100029883918916933026859856913350625 : Int) * 29633596530795640692216855562654487777058077130721 = (323817402100029883918916933026859856913350625 : Int) * 29633596530795640692216855562654487777058077130721 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP1 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 1 q11EdgeS003G027082P00LogP1 q11EdgeS003G027082P00LogP2 q11EdgeS003G027082P00LogP1_exact hBridge19
theorem q11EdgeS003G027082P00LogP3_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P00LogP3 := by
  have hBridge1 : q11EdgeS003G027082P00LogP3 = N3.frac (5827070551390921747417250670032173662885380260035313753584400140625) (161315665941451918543362396449868238768496918141868449610272149778135058769) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP2 = N3.frac (323817402100029883918916933026859856913350625) (29633596530795640692216855562654487777058077130721) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (29633596530795640692216855562654487777058077130721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161315665941451918543362396449868238768496918141868449610272149778135058769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323817402100029883918916933026859856913350625 : Int) * (17994927121275870394225 : Int) * (161315665941451918543362396449868238768496918141868449610272149778135058769 : Int) = (5827070551390921747417250670032173662885380260035313753584400140625 : Int) * 29633596530795640692216855562654487777058077130721 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP2 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (5827070551390921747417250670032173662885380260035313753584400140625) (161315665941451918543362396449868238768496918141868449610272149778135058769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161315665941451918543362396449868238768496918141868449610272149778135058769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161315665941451918543362396449868238768496918141868449610272149778135058769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5827070551390921747417250670032173662885380260035313753584400140625 : Int) * 161315665941451918543362396449868238768496918141868449610272149778135058769 = (5827070551390921747417250670032173662885380260035313753584400140625 : Int) * 161315665941451918543362396449868238768496918141868449610272149778135058769 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP2 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 2 q11EdgeS003G027082P00LogP2 q11EdgeS003G027082P00LogP3 q11EdgeS003G027082P00LogP2_exact hBridge19
theorem q11EdgeS003G027082P00LogP4_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P00LogP4 := by
  have hBridge1 : q11EdgeS003G027082P00LogP4 = N3.frac (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625) (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP3 = N3.frac (5827070551390921747417250670032173662885380260035313753584400140625) (161315665941451918543362396449868238768496918141868449610272149778135058769) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (161315665941451918543362396449868238768496918141868449610272149778135058769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5827070551390921747417250670032173662885380260035313753584400140625 : Int) * (17994927121275870394225 : Int) * (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 : Int) = (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625 : Int) * 161315665941451918543362396449868238768496918141868449610272149778135058769 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP3 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625) (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625 : Int) * 878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 = (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625 : Int) * 878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP3 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 3 q11EdgeS003G027082P00LogP3 q11EdgeS003G027082P00LogP4 q11EdgeS003G027082P00LogP3_exact hBridge19
theorem q11EdgeS003G027082P00LogP5_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P00LogP5 := by
  have hBridge1 : q11EdgeS003G027082P00LogP5 = N3.frac (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625) (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP4 = N3.frac (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625) (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104857709902812438275976497489963506606745461497521351985445208070671919364229364187890625 : Int) * (17994927121275870394225 : Int) * (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 : Int) = (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625 : Int) * 878150043349983431412641462129089770242227254497554618895072936093826123113767624347546784121979841 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP4 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625) (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625 : Int) * 4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 = (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625 : Int) * 4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP4 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 4 q11EdgeS003G027082P00LogP4 q11EdgeS003G027082P00LogP5 q11EdgeS003G027082P00LogP4_exact hBridge19
theorem q11EdgeS003G027082P00LogP6_exact : (q11EdgeS003G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P00LogP6 := by
  have hBridge1 : q11EdgeS003G027082P00LogP6 = N3.frac (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625) (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361) := rfl
  have hBridge2 : q11EdgeS003G027082P00LogP5 = N3.frac (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625) (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449) := rfl
  have hBridge3 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hInt4 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge8 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge10 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge9.trans hBridge8
  have hInt11 : (4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1886906847804996957476927511224159846047377542193874513627025946203001962473089476944906513655975108689931640625 : Int) * (17994927121275870394225 : Int) * (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 : Int) = (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625 : Int) * 4780363358605598064623506401426585194943856558757015237145442841860783878948698231994987947673758558144537607468720230342449 * 5443674910462199954552689 := rfl
  have hBridge15 : (q11EdgeS003G027082P00LogP5 * (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625) (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625 : Int) * 26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 = (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625 : Int) * 26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 := rfl
  have hBridge19 : (q11EdgeS003G027082P00LogP5 * (q11EdgeS003G027082P00LogY ^ 2)) = q11EdgeS003G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00LogY ^ 2) 5 q11EdgeS003G027082P00LogP5 q11EdgeS003G027082P00LogP6 q11EdgeS003G027082P00LogP5_exact hBridge19
def q11EdgeS003G027082P00LogPositive : QI := ⟨((1650818875863 : Rat) / 1099511627776), ((1650818875865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P00LogPositive_exact : logPos q11EdgeS003G027082P00LogArgument q11EdgeS003G027082P00LogK = q11EdgeS003G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P00LogArgument q11EdgeS003G027082P00LogK q11EdgeS003G027082P00LogDown q11EdgeS003G027082P00LogUp q11EdgeS003G027082P00LogY q11EdgeS003G027082P00LogH0 q11EdgeS003G027082P00LogP6 q11EdgeS003G027082P00LogPositive
    q11EdgeS003G027082P00LogDown_exact q11EdgeS003G027082P00LogUp_exact q11EdgeS003G027082P00LogY_exact q11EdgeS003G027082P00LogH0_exact q11EdgeS003G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00LogDown = N3.frac (1233656799591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P00LogUp = N3.frac (154207099949) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G027082P00LogY = N3.frac (134145171815) (2333168427367) := rfl
  have hBridge7 : q11EdgeS003G027082P00LogH0 = N3.frac (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132) (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157) := rfl
  have hBridge8 : q11EdgeS003G027082P00LogP6 = N3.frac (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625) (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1233656799591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233656799590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2333168427367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333168427366 rfl
  have hInt15 : (0 : Int) * 2333168427367 ≤ (134145171815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134145171815 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134145171815 : Int) * (3316449383509318665698123637176123918375639051247834232015966832924886073467135479260083766550573092699492380364076756428691132 : Int) * (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) = (444885672366608380063661342232103864446231136240064313200420444626050241314549601621226305935218977406889327527222408744974677697706844580 : Int) * 2333168427367 * 3312791807513679458784089936188623540096092595218611559341791889409523228111447874772526647737914680794164561975823119627317157 := rfl
  have hBridge21 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0) = N3.frac (444885672366608380063661342232103864446231136240064313200420444626050241314549601621226305935218977406889327527222408744974677697706844580) (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (444885672366608380063661342232103864446231136240064313200420444626050241314549601621226305935218977406889327527222408744974677697706844580 : Int) * (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) = (889771344733216760127322684464207728892462272480128626400840889252100482629099203242452611870437954813778655054444817489949355395413689160 : Int) * 1 * 7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) = N3.frac (889771344733216760127322684464207728892462272480128626400840889252100482629099203242452611870437954813778655054444817489949355395413689160) (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (60715444876554074760071129747820712606719421397892164184102846615372894554727178734333169612261249878341138635222452626384045722537744382558838360444290020044487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134145171815 : Int) * (33954751210887300805393863190062751477940295874024379675930089011353554768516547854601502295355953755593417858779916555612519775390625 : Int) * (60715444876554074760071129747820712606719421397892164184102846615372894554727178734333169612261249878341138635222452626384045722537744382558838360444290020044487 : Int) = (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 2333168427367 * 26022744078134110497028387567586133107490105148522694111784763096465425681985866984751699808964274163157639033722274478990269221892018847435083795361 := rfl
  have hBridge31 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) = N3.frac (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375) (60715444876554074760071129747820712606719421397892164184102846615372894554727178734333169612261249878341138635222452626384045722537744382558838360444290020044487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2333168427367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (134145171815 : Int) * (134145171815 : Int) * (5443674910462199954552689 : Int) = (17994927121275870394225 : Int) * 2333168427367 * 2333168427367 := rfl
  have hBridge36 : (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) = N3.frac (17994927121275870394225) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082P00LogY ^ 2) = (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogY) := pow_two q11EdgeS003G027082P00LogY
  have hBridge38 : (q11EdgeS003G027082P00LogY ^ 2) = N3.frac (17994927121275870394225) (5443674910462199954552689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5443674910462199954552689 - (17994927121275870394225 : Int) * 1) * (5443674910462199954552689 : Int) = (5425679983340924084158464 : Int) * 1 * 5443674910462199954552689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2)) = N3.frac (5425679983340924084158464) (5443674910462199954552689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (60715444876554074760071129747820712606719421397892164184102846615372894554727178734333169612261249878341138635222452626384045722537744382558838360444290020044487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5443674910462199954552689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60514740384889882527160770930791345967994973143417123290892863070043503375064408085717092694592998159467491101365283803342510369981066105276015323960144992141312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5425679983340924084158464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 5443674910462199954552689 * (60514740384889882527160770930791345967994973143417123290892863070043503375064408085717092694592998159467491101365283803342510369981066105276015323960144992141312 : Int) = (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 60715444876554074760071129747820712606719421397892164184102846615372894554727178734333169612261249878341138635222452626384045722537744382558838360444290020044487 * (5425679983340924084158464 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))) = N3.frac (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375) (60514740384889882527160770930791345967994973143417123290892863070043503375064408085717092694592998159467491101365283803342510369981066105276015323960144992141312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (60514740384889882527160770930791345967994973143417123290892863070043503375064408085717092694592998159467491101365283803342510369981066105276015323960144992141312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * (30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 : Int) = (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 1 * 60514740384889882527160770930791345967994973143417123290892863070043503375064408085717092694592998159467491101365283803342510369981066105276015323960144992141312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2)))) = N3.frac (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375) (30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G027082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G027082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G027082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((154207099949 : Int) * 1099511627776 - (1233656799591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1233656799591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1233656799591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1233656799591 : Int) = (1 : Int) * 1099511627776 * (1233656799591 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) / q11EdgeS003G027082P00LogDown) = N3.frac (1) (1233656799591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((889771344733216760127322684464207728892462272480128626400840889252100482629099203242452611870437954813778655054444817489949355395413689160 : Int) * 30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 - (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619) * (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) = (804602429144890803065393003128825523204211447448822228810665715906318591952885043226625219213650265289621826080314784276159527682727585527117144932420307344034415 : Int) * 7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 * 30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) = N3.frac (804602429144890803065393003128825523204211447448822228810665715906318591952885043226625219213650265289621826080314784276159527682727585527117144932420307344034415) (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((804602429144890803065393003128825523204211447448822228810665715906318591952885043226625219213650265289621826080314784276159527682727585527117144932420307344034415 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) * (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Int) = (5003948706268689670012847653175483281256164526212505377482001750631276727292695365699381381736456770253236763728407163530584271616980165628721627372897423162332992204146483260987 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogK : Rat) * L2.lo)) = N3.frac (5003948706268689670012847653175483281256164526212505377482001750631276727292695365699381381736456770253236763728407163530584271616980165628721627372897423162332992204146483260987) (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((889771344733216760127322684464207728892462272480128626400840889252100482629099203242452611870437954813778655054444817489949355395413689160 : Int) * 30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 + (4554865935120056265141147656377571797639946172332936007126435810356266090133664864626188163767641293127273555949121312624004467834860599365234375 : Int) * 7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619) * (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) = (804602429144892907413455028594820018414428693886992738465797333722753884366229427821558860966817722588553486730592209076542376176774017817181284638017214082315665 : Int) * 7729301251730972877191006810417502166922396628447821635478736180253412892366044043392410351559770783768542729695733634296227482331027435619 * 30257370192444941263580385465395672983997486571708561645446431535021751687532204042858546347296499079733745550682641901671255184990533052638007661980072496070656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) = N3.frac (804602429144892907413455028594820018414428693886992738465797333722753884366229427821558860966817722588553486730592209076542376176774017817181284638017214082315665) (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1233656799591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((804602429144892907413455028594820018414428693886992738465797333722753884366229427821558860966817722588553486730592209076542376176774017817181284638017214082315665 : Int) * 1233656799591 + (1 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) * (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) = (804602429150558545147362892812044278441488993648134639519941172812558241519953224193202069880271121177065244060604740900776487151072389403363800807755855237084561 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 * 1233656799591 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) / q11EdgeS003G027082P00LogDown)) = N3.frac (804602429150558545147362892812044278441488993648134639519941172812558241519953224193202069880271121177065244060604740900776487151072389403363800807755855237084561) (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((804602429150558545147362892812044278441488993648134639519941172812558241519953224193202069880271121177065244060604740900776487151072389403363800807755855237084561 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536) * (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Int) = (5003948706271392260047308099872779575516691032772032398712643256684423568841264297439072591503922711756401086768769015794728191520144163486205861119808078261900837329266070917573 : Int) * 6989452514454781431887069042506400459303419398064677740098125684590024639819939133900324206225491287418495222207690279286059947732813135159379769917396746592321536 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) / q11EdgeS003G027082P00LogDown)) + ((q11EdgeS003G027082P00LogK : Rat) * L2.hi)) = N3.frac (5003948706271392260047308099872779575516691032772032398712643256684423568841264297439072591503922711756401086768769015794728191520144163486205861119808078261900837329266070917573) (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1650818875863 : Int) * 3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 ≤ (5003948706268689670012847653175483281256164526212505377482001750631276727292695365699381381736456770253236763728407163530584271616980165628721627372897423162332992204146483260987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671354343561339944401888776838489559793791930289508822479135229374759992124675425406390259994651325973023224184553485212588889634982523142894247654111978145817907033753006374912 rfl
  have hInt114 : (5003948706268689670012847653175483281256164526212505377482001750631276727292695365699381381736456770253236763728407163530584271616980165628721627372897423162332992204146483260987 : Int) * 1099511627776 < ((1650818875863 : Int)+1) * 3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1661476330826964495088939280692104531289457828461729876527005329149383531959386737899046926354021201062926111966421875317339292839541562454801946955242397022182092966246993625087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogK : Rat) * L2.lo))) = N3.frac (1650818875863) 1099511627776 := root129_rdn_cert (1650818875863 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1650818875865 : Int)-1) * 3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 < (5003948706271392260047308099872779575516691032772032398712643256684423568841264297439072591503922711756401086768769015794728191520144163486205861119808078261900837329266070917573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1310052837173837186943392359872080918770838725497423172676635589070791168489926821126100862430579879854435419036890616543872284122724748867004052809114350646722117988543153307647 rfl
  have hInt118 : (5003948706271392260047308099872779575516691032772032398712643256684423568841264297439072591503922711756401086768769015794728191520144163486205861119808078261900837329266070917573 : Int) * 1099511627776 ≤ (1650818875865 : Int) * 3332830674388304439490828057530594091083249758751238699006140558524143524084062163305437186348672527035949336150975360529928182474524085597696194609354375168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022777837214467252547435697658513172312411033253815526329504969453352355594135342179336323918092647181513917114084743986055898351799336730692141800240024521277882011456846692352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) / q11EdgeS003G027082P00LogDown)) + ((q11EdgeS003G027082P00LogK : Rat) * L2.hi))) = N3.frac (1650818875865) 1099511627776 := root129_rup_cert (1650818875865 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082P00LogPositive.lo = N3.frac (1650818875863) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G027082P00LogPositive.hi = N3.frac (1650818875865) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1650818875863 : Int) * 1099511627776 = (1650818875863 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogK : Rat) * L2.lo))) = q11EdgeS003G027082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1650818875865 : Int) * 1099511627776 = (1650818875865 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P00LogY * q11EdgeS003G027082P00LogP6) / ((1 : Rat) - (q11EdgeS003G027082P00LogY ^ 2))))) + ((q11EdgeS003G027082P00LogUp - q11EdgeS003G027082P00LogDown) / q11EdgeS003G027082P00LogDown)) + ((q11EdgeS003G027082P00LogK : Rat) * L2.hi))) = q11EdgeS003G027082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082P00LogValue : QI := ⟨((1650818875863 : Rat) / 1099511627776), ((1650818875865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P00LogValue_exact : logI q11EdgeS003G027082P00LogArgument = q11EdgeS003G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P00LogArgument q11EdgeS003G027082P00LogK q11EdgeS003G027082P00LogPositive q11EdgeS003G027082P00LogValue q11EdgeS003G027082P00LogK_exact q11EdgeS003G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00LogArgument = N3.frac (74254654490961535828182830219035441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (74254654490961535828182830219035441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74254654490961535828182830219035440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P00LogPositive.lo = N3.frac (1650818875863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P00LogPositive.hi = N3.frac (1650818875865) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082P00LogValue.lo = N3.frac (1650818875863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P00LogValue.hi = N3.frac (1650818875865) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1650818875863 : Int) * 1099511627776 = (1650818875863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P00LogPositive.lo = q11EdgeS003G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1650818875865 : Int) * 1099511627776 = (1650818875865 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082P00LogPositive.hi = q11EdgeS003G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P00AtanMagnitude : Rat := ((268098185454457479 : Rat) / 48764920250000000)
def q11EdgeS003G027082P00AtanReduced : Rat := ((48764920250000000 : Rat) / 268098185454457479)
def q11EdgeS003G027082P00AtanRatio : Rat := ((-4296382614968087 : Rat) / 65950450709872348)
def q11EdgeS003G027082P00AtanDown : Rat := ((-71628360257 : Rat) / 1099511627776)
def q11EdgeS003G027082P00AtanUp : Rat := ((-1119193129 : Rat) / 17179869184)
def q11EdgeS003G027082P00AtanIndex : Nat := 1
theorem q11EdgeS003G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P00AtanArgument = q11EdgeS003G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P00AtanArgument = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (268098185454457479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268098185454457479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P00AtanMagnitude = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (268098185454457479 : Int) * 48764920250000000 = (268098185454457479 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082P00AtanArgument = q11EdgeS003G027082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P00AtanMagnitude = q11EdgeS003G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P00AtanMagnitude = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (268098185454457479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219333265204457478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (268098185454457479 : Int) = (48764920250000000 : Int) * 1 * (268098185454457479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P00AtanMagnitude) = N3.frac (48764920250000000) (268098185454457479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P00AtanReduced = N3.frac (48764920250000000) (268098185454457479) := rfl
  have hInt14 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 268098185454457479 = (48764920250000000 : Int) * 268098185454457479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P00AtanMagnitude) = q11EdgeS003G027082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P00AtanIndex_exact : atIdx q11EdgeS003G027082P00AtanReduced = q11EdgeS003G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P00AtanReduced = N3.frac (48764920250000000) (268098185454457479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (268098185454457479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268098185454457478 rfl
  have hInt12 : (1 : Int) * 268098185454457479 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122021176545542521 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (268098185454457479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268098185454457478 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 268098185454457479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414175194363372436 rfl
  have hBridge25 : q11EdgeS003G027082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P00AtanIndex]
theorem q11EdgeS003G027082P00AtanRatio_exact : (q11EdgeS003G027082P00AtanReduced - (q11EdgeS003G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P00AtanReduced * ((q11EdgeS003G027082P00AtanIndex : Rat) / 4)) = q11EdgeS003G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P00AtanReduced = N3.frac (48764920250000000) (268098185454457479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1072392741817829916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 268098185454457479) * (1072392741817829916 : Int) = (-73038504454457479 : Int) * 268098185454457479 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P00AtanReduced - ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-73038504454457479) (1072392741817829916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (268098185454457479 : Int) = (12191230062500000 : Int) * 268098185454457479 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P00AtanReduced * ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (268098185454457479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 268098185454457479 + (12191230062500000 : Int) * 1) * (268098185454457479 : Int) = (280289415516957479 : Int) * 1 * 268098185454457479 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P00AtanReduced * ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (280289415516957479) (268098185454457479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072392741817829916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (268098185454457479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65950450709872348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280289415516957479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-73038504454457479 : Int) * 268098185454457479 * (65950450709872348 : Int) = (-4296382614968087 : Int) * 1072392741817829916 * (280289415516957479 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P00AtanReduced - ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P00AtanReduced * ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4296382614968087) (65950450709872348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P00AtanRatio = N3.frac (-4296382614968087) (65950450709872348) := rfl
  have hInt35 : (65950450709872348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (65950450709872348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4296382614968087 : Int) * 65950450709872348 = (-4296382614968087 : Int) * 65950450709872348 := rfl
  have hBridge38 : ((q11EdgeS003G027082P00AtanReduced - ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P00AtanReduced * ((q11EdgeS003G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P00AtanDown_exact : rdn q11EdgeS003G027082P00AtanRatio = q11EdgeS003G027082P00AtanDown := by
  have hBridge1 : q11EdgeS003G027082P00AtanRatio = N3.frac (-4296382614968087) (65950450709872348) := rfl
  have hInt2 : 0 < (65950450709872348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71628360257 : Int) * 65950450709872348 ≤ (-4296382614968087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26189129363688924 rfl
  have hInt4 : (-4296382614968087 : Int) * 1099511627776 < ((-71628360257 : Int)+1) * 65950450709872348 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39761321346183423 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P00AtanRatio) = N3.frac (-71628360257) 1099511627776 := root129_rdn_cert (-71628360257 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71628360257 : Int) * 1099511627776 = (-71628360257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P00AtanRatio) = q11EdgeS003G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P00AtanUp_exact : rup q11EdgeS003G027082P00AtanRatio = q11EdgeS003G027082P00AtanUp := by
  have hBridge1 : q11EdgeS003G027082P00AtanRatio = N3.frac (-4296382614968087) (65950450709872348) := rfl
  have hInt2 : 0 < (65950450709872348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71628360256 : Int)-1) * 65950450709872348 < (-4296382614968087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26189129363688923 rfl
  have hInt4 : (-4296382614968087 : Int) * 1099511627776 ≤ (-71628360256 : Int) * 65950450709872348 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39761321346183424 rfl
  have hBridge5 : (rup q11EdgeS003G027082P00AtanRatio) = N3.frac (-71628360256) 1099511627776 := root129_rup_cert (-71628360256 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P00AtanUp = N3.frac (-1119193129) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71628360256 : Int) * 17179869184 = (-1119193129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P00AtanRatio) = q11EdgeS003G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P00AtanH0 : Rat := ((8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G027082P00AtanH1 : Rat := ((2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G027082P00AtanH2 : Rat := ((1220725511004341467006892167162828946520458262947459159578665248272234054213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G027082P00AtanH3 : Rat := ((144212724774870177032871418148711243071030763435839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G027082P00AtanH4 : Rat := ((13252008417822961727813495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P00AtanP1 : Rat := ((5130621993106577106049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082P00AtanP2 : Rat := ((26323282036148905737501944150847779792390401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082P00AtanP3 : Rat := ((135054809745412856020835738118938377856167744492878983970586635649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082P00AtanP4 : Rat := ((692915177154639680746106688880834269855709707864442370020536957172593811421305596940801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082P00AtanP5 : Rat := ((3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082P00AtanP6 : Rat := ((18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082P00AtanH6_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 6 0 = q11EdgeS003G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P00AtanH5_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 5 1 = q11EdgeS003G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5130621993106577106049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH6)) = q11EdgeS003G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 5 0 q11EdgeS003G027082P00AtanH6 q11EdgeS003G027082P00AtanH5 q11EdgeS003G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b05d939e6f8f8ab2 : q11EdgeS003G027082P00AtanH4 = N3.frac (13252008417822961727813495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanH4_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 4 2 = q11EdgeS003G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH4 = N3.frac (13252008417822961727813495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b05d939e6f8f8ab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5130621993106577106049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5130621993106577106049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH5) = N3.frac (-5130621993106577106049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5130621993106577106049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252008417822961727813495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH5)) = N3.frac (13252008417822961727813495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252008417822961727813495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252008417822961727813495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH5)) = q11EdgeS003G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 4 1 q11EdgeS003G027082P00AtanH5 q11EdgeS003G027082P00AtanH4 q11EdgeS003G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c64191dcac95d15f : q11EdgeS003G027082P00AtanH3 = N3.frac (144212724774870177032871418148711243071030763435839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanH3_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 3 3 = q11EdgeS003G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH3 = N3.frac (144212724774870177032871418148711243071030763435839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c64191dcac95d15f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH4 = N3.frac (13252008417822961727813495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b05d939e6f8f8ab2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5130621993106577106049 : Int) * (13252008417822961727813495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-67991045841315981327625755742967982129508331255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH4) = N3.frac (-67991045841315981327625755742967982129508331255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-67991045841315981327625755742967982129508331255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144212724774870177032871418148711243071030763435839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH4)) = N3.frac (144212724774870177032871418148711243071030763435839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144212724774870177032871418148711243071030763435839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144212724774870177032871418148711243071030763435839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH4)) = q11EdgeS003G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 3 2 q11EdgeS003G027082P00AtanH4 q11EdgeS003G027082P00AtanH3 q11EdgeS003G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9880ad78a8a45db : q11EdgeS003G027082P00AtanH2 = N3.frac (1220725511004341467006892167162828946520458262947459159578665248272234054213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanH2_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 2 4 = q11EdgeS003G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH2 = N3.frac (1220725511004341467006892167162828946520458262947459159578665248272234054213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9880ad78a8a45db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH3 = N3.frac (144212724774870177032871418148711243071030763435839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c64191dcac95d15f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5130621993106577106049 : Int) * (144212724774870177032871418148711243071030763435839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-739900977415774678866600170402716989597615517468955679921569844710290111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH3) = N3.frac (-739900977415774678866600170402716989597615517468955679921569844710290111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-739900977415774678866600170402716989597615517468955679921569844710290111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220725511004341467006892167162828946520458262947459159578665248272234054213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH3)) = N3.frac (1220725511004341467006892167162828946520458262947459159578665248272234054213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220725511004341467006892167162828946520458262947459159578665248272234054213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220725511004341467006892167162828946520458262947459159578665248272234054213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH3)) = q11EdgeS003G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 2 3 q11EdgeS003G027082P00AtanH3 q11EdgeS003G027082P00AtanH2 q11EdgeS003G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33fa4f3dd8b5b096 : q11EdgeS003G027082P00AtanH1 = N3.frac (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanH1_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 1 5 = q11EdgeS003G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH1 = N3.frac (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33fa4f3dd8b5b096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH2 = N3.frac (1220725511004341467006892167162828946520458262947459159578665248272234054213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9880ad78a8a45db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5130621993106577106049 : Int) * (1220725511004341467006892167162828946520458262947459159578665248272234054213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6263081154305139241350474252453644386228504244400968797441826218535841110111752909327008116234437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH2) = N3.frac (-6263081154305139241350474252453644386228504244400968797441826218535841110111752909327008116234437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6263081154305139241350474252453644386228504244400968797441826218535841110111752909327008116234437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH2)) = N3.frac (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH2)) = q11EdgeS003G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 1 4 q11EdgeS003G027082P00AtanH2 q11EdgeS003G027082P00AtanH1 q11EdgeS003G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ca2f8aab70f3302 : q11EdgeS003G027082P00AtanH0 = N3.frac (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanH0_exact : hsum (-q11EdgeS003G027082P00AtanDown ^ 2) 0 6 = q11EdgeS003G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge8 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (-5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P00AtanH0 = N3.frac (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ca2f8aab70f3302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P00AtanH1 = N3.frac (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33fa4f3dd8b5b096
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5130621993106577106049 : Int) * (2460801945334346005924899596373379047979895219077532980491391230816127942166528082367194202295510843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12625444581411844506163482270505599189903415547431771833875506116407691410519660152357076278252024079722396717351040389307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH1) = N3.frac (-12625444581411844506163482270505599189903415547431771833875506116407691410519660152357076278252024079722396717351040389307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12625444581411844506163482270505599189903415547431771833875506116407691410519660152357076278252024079722396717351040389307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH1)) = N3.frac (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P00AtanDown ^ 2)) * q11EdgeS003G027082P00AtanH1)) = q11EdgeS003G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P00AtanDown ^ 2) 0 5 q11EdgeS003G027082P00AtanH1 q11EdgeS003G027082P00AtanH0 q11EdgeS003G027082P00AtanH1_exact hBridge33
theorem q11EdgeS003G027082P00AtanP0_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3ed4c87badf145a2 : q11EdgeS003G027082P00AtanP1 = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP1_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP1 = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ed4c87badf145a2
  have hBridge2 : q11EdgeS003G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP0 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5130621993106577106049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5130621993106577106049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP0 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 0 q11EdgeS003G027082P00AtanP0 q11EdgeS003G027082P00AtanP1 q11EdgeS003G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a323e358162680d : q11EdgeS003G027082P00AtanP2 = N3.frac (26323282036148905737501944150847779792390401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP2_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP2 = N3.frac (26323282036148905737501944150847779792390401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a323e358162680d
  have hBridge2 : q11EdgeS003G027082P00AtanP1 = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ed4c87badf145a2
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5130621993106577106049 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26323282036148905737501944150847779792390401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP1 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (26323282036148905737501944150847779792390401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26323282036148905737501944150847779792390401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26323282036148905737501944150847779792390401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP1 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 1 q11EdgeS003G027082P00AtanP1 q11EdgeS003G027082P00AtanP2 q11EdgeS003G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_006dbe8dc5c7b83b : q11EdgeS003G027082P00AtanP3 = N3.frac (135054809745412856020835738118938377856167744492878983970586635649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP3_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP3 = N3.frac (135054809745412856020835738118938377856167744492878983970586635649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_006dbe8dc5c7b83b
  have hBridge2 : q11EdgeS003G027082P00AtanP2 = N3.frac (26323282036148905737501944150847779792390401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a323e358162680d
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26323282036148905737501944150847779792390401 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (135054809745412856020835738118938377856167744492878983970586635649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP2 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (135054809745412856020835738118938377856167744492878983970586635649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135054809745412856020835738118938377856167744492878983970586635649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (135054809745412856020835738118938377856167744492878983970586635649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP2 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 2 q11EdgeS003G027082P00AtanP2 q11EdgeS003G027082P00AtanP3 q11EdgeS003G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c26a98b969ff6e75 : q11EdgeS003G027082P00AtanP4 = N3.frac (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP4_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP4 = N3.frac (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c26a98b969ff6e75
  have hBridge2 : q11EdgeS003G027082P00AtanP3 = N3.frac (135054809745412856020835738118938377856167744492878983970586635649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_006dbe8dc5c7b83b
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135054809745412856020835738118938377856167744492878983970586635649 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP3 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP3 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 3 q11EdgeS003G027082P00AtanP3 q11EdgeS003G027082P00AtanP4 q11EdgeS003G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5314652d2aa3a301 : q11EdgeS003G027082P00AtanP5 = N3.frac (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP5_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP5 = N3.frac (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5314652d2aa3a301
  have hBridge2 : q11EdgeS003G027082P00AtanP4 = N3.frac (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c26a98b969ff6e75
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (692915177154639680746106688880834269855709707864442370020536957172593811421305596940801 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP4 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP4 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 4 q11EdgeS003G027082P00AtanP4 q11EdgeS003G027082P00AtanP5 q11EdgeS003G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb7478f463673037 : q11EdgeS003G027082P00AtanP6 = N3.frac (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanP6_exact : (q11EdgeS003G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P00AtanP6 = N3.frac (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb7478f463673037
  have hBridge2 : q11EdgeS003G027082P00AtanP5 = N3.frac (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5314652d2aa3a301
  have hBridge3 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71628360257 : Int) * (-71628360257 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5130621993106577106049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P00AtanDown ^ 2) = (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanDown) := pow_two q11EdgeS003G027082P00AtanDown
  have hBridge10 : (q11EdgeS003G027082P00AtanDown ^ 2) = N3.frac (5130621993106577106049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3555085847266934402345045282423678177134522086894918543771638257924936571326352386274716723659589998152005249 : Int) * (5130621993106577106049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P00AtanP5 * (q11EdgeS003G027082P00AtanDown ^ 2)) = N3.frac (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P00AtanP5 * (q11EdgeS003G027082P00AtanDown ^ 2)) = q11EdgeS003G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P00AtanDown ^ 2) 5 q11EdgeS003G027082P00AtanP5 q11EdgeS003G027082P00AtanP6 q11EdgeS003G027082P00AtanP5_exact hBridge19
def q11EdgeS003G027082P00AtanSeries : QI := ⟨((-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033 : Rat) / (45045 * 2 ^ 520)), ((-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G027082P00AtanShifted : QI := ⟨((2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P00AtanPositive : QI := ⟨((20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P00AtanValue : QI := ⟨((764639612963 : Rat) / 549755813888), ((191159903241 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2c1896c20f4e007c : q11EdgeS003G027082P00AtanSeries.lo = N3.frac (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e7afc737880ed77 : q11EdgeS003G027082P00AtanSeries.hi = N3.frac (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanSeries_exact : atser q11EdgeS003G027082P00AtanRatio = q11EdgeS003G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P00AtanRatio q11EdgeS003G027082P00AtanDown q11EdgeS003G027082P00AtanUp q11EdgeS003G027082P00AtanH0 q11EdgeS003G027082P00AtanP6 q11EdgeS003G027082P00AtanSeries
    q11EdgeS003G027082P00AtanDown_exact q11EdgeS003G027082P00AtanUp_exact q11EdgeS003G027082P00AtanH0_exact q11EdgeS003G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00AtanDown = N3.frac (-71628360257) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P00AtanUp = N3.frac (-1119193129) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G027082P00AtanH0 = N3.frac (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ca2f8aab70f3302
  have hBridge7 : q11EdgeS003G027082P00AtanP6 = N3.frac (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb7478f463673037
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-71628360257 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71628360256 rfl
  have hBridge11 : q11EdgeS003G027082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-71628360257 : Int) * (8934870382989726418651596448719930545362527156605827700124359164296936318877835079239364072837425561845682094168219024158533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-639990114642387688645046954597093011599245575841308083850177361921520406769969001027989311344781906336303150880975391022508388004622981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) = N3.frac (-639990114642387688645046954597093011599245575841308083850177361921520406769969001027989311344781906336303150880975391022508388004622981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082P00AtanDown) = N3.frac (71628360257) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-71628360257) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (71628360257 : Int) * (18239801635369663347717267185193673924915104243400439128012232942508652655030328313132940073113140586186409438179747234444677651201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) = N3.frac (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat)) = N3.frac (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-639990114642387688645046954597093011599245575841308083850177361921520406769969001027989311344781906336303150880975391022508388004622981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) - (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat))) = N3.frac (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-639990114642387688645046954597093011599245575841308083850177361921520406769969001027989311344781906336303150880975391022508388004622981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1306487082554475999639101072520576812211206254886996068573259161509012941714191899674073335890539953428048292995243905230002810136461816718657 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10058107460561012792737656242723268588436920627920040813269862267271352301611756179714018070576803634331822287710811102522884756792225655786496171372809388852023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) + (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat))) = N3.frac (-10058107460561012792737656242723268588436920627920040813269862267271352301611756179714018070576803634331822287710811102522884756792225655786496171372809388852023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1119193129 : Int) * 1099511627776 - (-71628360257 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G027082P00AtanUp - q11EdgeS003G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10058107460561012792737656242723268588436920627920040813269862267271352301611756179714018070576803634331822287710811102522884756792225655786496171372809388852023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) + (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P00AtanUp - q11EdgeS003G027082P00AtanDown)) = N3.frac (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082P00AtanSeries.lo = N3.frac (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c1896c20f4e007c
  have hBridge53 : q11EdgeS003G027082P00AtanSeries.hi = N3.frac (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e7afc737880ed77
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) - (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat))) = q11EdgeS003G027082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082P00AtanDown * q11EdgeS003G027082P00AtanH0) + (((-q11EdgeS003G027082P00AtanDown) * q11EdgeS003G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P00AtanUp - q11EdgeS003G027082P00AtanDown)) = q11EdgeS003G027082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3611e40671fb351d : q11EdgeS003G027082P00AtanShifted.lo = N3.frac (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb2f066654cf8ee1 : q11EdgeS003G027082P00AtanShifted.hi = N3.frac (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanShifted_exact : atanS q11EdgeS003G027082P00AtanReduced = q11EdgeS003G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P00AtanReduced q11EdgeS003G027082P00AtanRatio q11EdgeS003G027082P00AtanIndex q11EdgeS003G027082P00AtanSeries q11EdgeS003G027082P00AtanShifted
    q11EdgeS003G027082P00AtanIndex_exact q11EdgeS003G027082P00AtanRatio_exact q11EdgeS003G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P00AtanSeries.lo = N3.frac (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c1896c20f4e007c
  have hBridge9 : q11EdgeS003G027082P00AtanSeries.hi = N3.frac (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e7afc737880ed77
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10058107460561021846693138345241946087407353195517349436929208634154107514297745437173704149926668375660040009152688358897555213832488899705970417053199249145033 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P00AtanSeries.lo) = N3.frac (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10058107460420393629288672372660684541220887451677595209933518641780901576365431309738881728218484445919327291869916698410520995463900201722022630561187547874103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P00AtanSeries.hi) = N3.frac (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P00AtanShifted.lo = N3.frac (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3611e40671fb351d
  have hBridge21 : q11EdgeS003G027082P00AtanShifted.hi = N3.frac (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb2f066654cf8ee1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P00AtanSeries.lo) = q11EdgeS003G027082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P00AtanSeries.hi) = q11EdgeS003G027082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cdad90ad9f41b134 : q11EdgeS003G027082P00AtanPositive.lo = N3.frac (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33def57c7e3f2b76 : q11EdgeS003G027082P00AtanPositive.hi = N3.frac (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P00AtanPositive_exact : atanP q11EdgeS003G027082P00AtanMagnitude = q11EdgeS003G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P00AtanMagnitude q11EdgeS003G027082P00AtanReduced q11EdgeS003G027082P00AtanShifted q11EdgeS003G027082P00AtanPositive
    q11EdgeS003G027082P00AtanReduced_exact q11EdgeS003G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00AtanMagnitude = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (268098185454457479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219333265204457478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P00AtanShifted.lo = N3.frac (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3611e40671fb351d
  have hBridge24 : q11EdgeS003G027082P00AtanShifted.hi = N3.frac (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb2f066654cf8ee1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2652991570746797762941373615153828590475898382383586426017921298405899063441521988420331253410107371199251325236507161994714235950971890055502969978690879421817220574237223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P00AtanShifted.hi) = N3.frac (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2652991570733386411001820279660564882285187793419660531808289215898940947854431712278798811850856411172646347028311773113413640599255090011039817432622789222206758661665003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P00AtanShifted.lo) = N3.frac (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P00AtanPositive.lo = N3.frac (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdad90ad9f41b134
  have hBridge46 : q11EdgeS003G027082P00AtanPositive.hi = N3.frac (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33def57c7e3f2b76
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P00AtanShifted.hi) = q11EdgeS003G027082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P00AtanShifted.lo) = q11EdgeS003G027082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P00AtanValue_exact : atanI q11EdgeS003G027082P00AtanArgument = q11EdgeS003G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P00AtanArgument q11EdgeS003G027082P00AtanMagnitude q11EdgeS003G027082P00AtanPositive q11EdgeS003G027082P00AtanValue
    q11EdgeS003G027082P00AtanMagnitude_exact q11EdgeS003G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00AtanArgument = N3.frac (268098185454457479) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (268098185454457479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268098185454457479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P00AtanPositive.lo = N3.frac (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdad90ad9f41b134
  have hBridge10 : q11EdgeS003G027082P00AtanPositive.hi = N3.frac (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33def57c7e3f2b76
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1529279225926 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13030966126174097232522880743528739696719996699257000816858266892196809279280195987372224040097917687835569576471053940892413120970266533445952166109306486472957197164899991552 rfl
  have hInt13 : (20508381407713699167031595012711569866453534431548340131869861028266718090743179664188274694289779980287425500761345932415514979508760205351600801999924064721667699157908789127 : Int) * 1099511627776 < ((1529279225926 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1714021867094073820951532245831180684439867397143984527369219075392225406624660545099466090784117588050599492181540398968606011140674219562766186417037705527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P00AtanPositive.lo) = N3.frac (1529279225926) 1099511627776 := root129_rdn_cert (1529279225926 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1529279225928 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13031915615702457595696395855243165660891975021839162165492967335232375912533100361363016966767505350807225824281883811950211530242882350205054789284809459613317128443444330495 rfl
  have hInt17 : (20508381407727110519044873288171174429911617085459065627985292431255681133051407370167752309278555222976388929623951497676246420203739977095369050206546858686321752833112729721 : Int) * 1099511627776 ≤ (1529279225928 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1713072377565713457778017134116754720267889074561823178734518632356658773371756171108673164114529925078943244370710527910807601868058402803663563241534732386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G027082P00AtanPositive.hi) = N3.frac (1529279225928) 1099511627776 := root129_rup_cert (1529279225928 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P00AtanValue.lo = N3.frac (764639612963) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G027082P00AtanValue.hi = N3.frac (191159903241) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1529279225926 : Int) * 549755813888 = (764639612963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P00AtanPositive.lo) = q11EdgeS003G027082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1529279225928 : Int) * 137438953472 = (191159903241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P00AtanPositive.hi) = q11EdgeS003G027082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P00 : EV := ⟨⟨((4232679179 : Rat) / 549755813888), ((4232679181 : Rat) / 549755813888)⟩, ⟨((1650818875863 : Rat) / 2199023255552), ((1650818875865 : Rat) / 2199023255552)⟩, ⟨((764639612963 : Rat) / 549755813888), ((191159903241 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G027082P00AtU_exact : edge q11EdgeS003G027082P00U q11EdgeS003G027082Y = q11EdgeS003G027082P00 := by
  refine q11Edge082_exact q11EdgeS003G027082P00U q11EdgeS003G027082Y q11EdgeS003G027082P00LogArgument q11EdgeS003G027082P00AtanArgument q11EdgeS003G027082P00LogValue q11EdgeS003G027082P00AtanValue q11EdgeS003G027082P00
    q11EdgeS003G027082P00LogArgument_exact q11EdgeS003G027082P00AtanArgument_exact q11EdgeS003G027082P00LogValue_exact q11EdgeS003G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P00U = N3.frac (268098185454457479) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (268098185454457479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268098185454457479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P00LogValue.lo = N3.frac (1650818875863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P00LogValue.hi = N3.frac (1650818875865) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1650818875863 : Int) * (2199023255552 : Int) = (1650818875863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) = N3.frac (1650818875863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1650818875865 : Int) * (2199023255552 : Int) = (1650818875865 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) = N3.frac (1650818875865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P00AtanValue.lo = N3.frac (764639612963) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G027082P00AtanValue.hi = N3.frac (191159903241) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1650818875863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-548204379689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-548204379689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (268098185454457479 : Int) * (-548204379689 : Int) * (282855353091917695900712960000 : Int) = (-146972599452807344835221744031 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (-146972599452807344835221744031) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (764639612963 : Int) * (883922978412242799689728 : Int) = (466094871826644515009375 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.lo) = N3.frac (466094871826644515009375) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-146972599452807344835221744031 : Int) * 883922978412242799689728 + (466094871826644515009375 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (2177759531718899967778255969 : Int) * 282855353091917695900712960000 * 883922978412242799689728 := rfl
  have hBridge57 : ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.lo)) = N3.frac (2177759531718899967778255969) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1650818875865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-548204379687 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-548204379687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (268098185454457479 : Int) * (-548204379687 : Int) * (282855353091917695900712960000 : Int) = (-146972599452271148464312829073 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (-146972599452271148464312829073) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (220980744603060699922432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (191159903241 : Int) * (220980744603060699922432 : Int) = (116523717956813519128125 : Int) * 25725544500521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.hi) = N3.frac (116523717956813519128125) (220980744603060699922432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (220980744603060699922432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-146972599452271148464312829073 : Int) * 220980744603060699922432 + (116523717956813519128125 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (2177759532450156019687170927 : Int) * 282855353091917695900712960000 * 220980744603060699922432 := rfl
  have hBridge77 : ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.hi)) = N3.frac (2177759532450156019687170927) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (8465358358 : Int) * 282855353091917695900712960000 ≤ (2177759531718899967778255969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223240597594781376598658514944 rfl
  have hInt80 : (2177759531718899967778255969 : Int) * 1099511627776 < ((8465358358 : Int)+1) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59614755497136319302054445055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.lo))) = N3.frac (8465358358) 1099511627776 := root129_rdn_cert (8465358358 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((8465358362 : Int)-1) * 282855353091917695900712960000 < (2177759532450156019687170927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178699070274450526453054308351 rfl
  have hInt84 : (2177759532450156019687170927 : Int) * 1099511627776 ≤ (8465358362 : Int) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104156282817467169447658651648 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.hi))) = N3.frac (8465358362) 1099511627776 := root129_rup_cert (8465358362 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P00.g.lo = N3.frac (4232679179) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8465358358 : Int) * 549755813888 = (4232679179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.lo))) = q11EdgeS003G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P00.g.hi = N3.frac (4232679181) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8465358362 : Int) * 549755813888 = (4232679181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P00AtanValue.hi))) = q11EdgeS003G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P00.l.lo = N3.frac (1650818875863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1650818875863 : Int) * 2199023255552 = (1650818875863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.lo) = q11EdgeS003G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P00.l.hi = N3.frac (1650818875865) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1650818875865 : Int) * 2199023255552 = (1650818875865 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P00LogValue.hi) = q11EdgeS003G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P00.a.lo = N3.frac (764639612963) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (764639612963 : Int) * 549755813888 = (764639612963 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G027082P00AtanValue.lo = q11EdgeS003G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P00.a.hi = N3.frac (191159903241) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191159903241 : Int) * 137438953472 = (191159903241 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G027082P00AtanValue.hi = q11EdgeS003G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P00_exact : edge (q11EdgeS003G027082X - pinnedEdge 0) q11EdgeS003G027082Y = q11EdgeS003G027082P00 := by
  rw [q11EdgeS003G027082P00U_exact]
  exact q11EdgeS003G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
