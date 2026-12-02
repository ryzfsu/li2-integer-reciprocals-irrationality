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
def q11EdgeS003G027082P02U : Rat := ((235941254828806229 : Rat) / 128627722502605000)
def q11EdgeS003G027082P02LogArgument : Rat := ((58046293177180538735962097229200441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082P02AtanArgument : Rat := ((235941254828806229 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082P02U_exact : q11EdgeS003G027082X - pinnedEdge 2 = q11EdgeS003G027082P02U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (16 : Int) * 128627722502605000) * (128627722502605000 : Int) = (235941254828806229 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 2) = N3.frac (235941254828806229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P02U = N3.frac (235941254828806229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (235941254828806229 : Int) * 128627722502605000 = (235941254828806229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 2) = q11EdgeS003G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P02LogArgument_exact : q11EdgeS003G027082P02U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P02LogArgument := by
  have hBridge1 : q11EdgeS003G027082P02U = N3.frac (235941254828806229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235941254828806229 : Int) * (235941254828806229 : Int) * (16545090996207156684231786025000000 : Int) = (55668275730191678673462097229200441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082P02U * q11EdgeS003G027082P02U) = N3.frac (55668275730191678673462097229200441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02U ^ 2) = (q11EdgeS003G027082P02U * q11EdgeS003G027082P02U) := pow_two q11EdgeS003G027082P02U
  have hBridge8 : (q11EdgeS003G027082P02U ^ 2) = N3.frac (55668275730191678673462097229200441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55668275730191678673462097229200441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P02U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P02LogArgument = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 = (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P02U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P02AtanArgument_exact : q11EdgeS003G027082P02U / q11EdgeS003G027082Y = q11EdgeS003G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P02U = N3.frac (235941254828806229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235941254828806229 : Int) * 25725544500521 * (48764920250000000 : Int) = (235941254828806229 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P02U / q11EdgeS003G027082Y) = N3.frac (235941254828806229) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P02AtanArgument = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235941254828806229 : Int) * 48764920250000000 = (235941254828806229 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P02U / q11EdgeS003G027082Y) = q11EdgeS003G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P02LogK : Int := 2
def q11EdgeS003G027082P02LogDown : Rat := ((482186637053 : Rat) / 549755813888)
def q11EdgeS003G027082P02LogUp : Rat := ((964373274107 : Rat) / 1099511627776)
def q11EdgeS003G027082P02LogY : Rat := ((-67569176835 : Rat) / 1031942450941)
theorem q11EdgeS003G027082P02LogK_exact : logRed q11EdgeS003G027082P02LogArgument = q11EdgeS003G027082P02LogK := by
  have hBridge1 : q11EdgeS003G027082P02LogArgument = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6835160532703545042679519553630839 : Int) * 58046293177180538735962097229200441 + (23980268968321593763618173163716258 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P02LogArgument.num = (58046293177180538735962097229200441 : Int) ∧ q11EdgeS003G027082P02LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (-6835160532703545042679519553630839) (23980268968321593763618173163716258) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 58046293177180538735962097229200441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (58046293177180538735962097229200441 : Nat) < 2 ^ (115 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 58046293177180538735962097229200441 = 115 := N3.log2 hInt5 hInt6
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
  have hInt21 : (58046293177180538735962097229200441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P02LogArgument / pow2z (2 : Int)) = N3.frac (58046293177180538735962097229200441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (58046293177180538735962097229200441 : Int) * 3 ≤ (4 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90582576407772890739822284712398677 rfl
  have hBridge42 : (q11EdgeS003G027082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66180363984828626736927144100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66180363984828626736927144099999999 rfl
  have hInt45 : (2 : Int) * 66180363984828626736927144100000000 ≤ (58046293177180538735962097229200441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41778151561884362734032003487601323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 113 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 58046293177180538735962097229200441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G027082P02LogDown_exact : rdn (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK) = q11EdgeS003G027082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogArgument = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66180363984828626736927144100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58046293177180538735962097229200441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK) = N3.frac (58046293177180538735962097229200441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66180363984828626736927144100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (964373274106 : Int) * 66180363984828626736927144100000000 ≤ (58046293177180538735962097229200441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28709246200105904615895568287049216 rfl
  have hInt18 : (58046293177180538735962097229200441 : Int) * 1099511627776 < ((964373274106 : Int)+1) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37471117784722722121031575812950783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK)) = N3.frac (964373274106) 1099511627776 := root129_rdn_cert (964373274106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P02LogDown = N3.frac (482186637053) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (964373274106 : Int) * 549755813888 = (482186637053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK)) = q11EdgeS003G027082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P02LogUp_exact : rup (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK) = q11EdgeS003G027082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogArgument = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66180363984828626736927144100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58046293177180538735962097229200441 : Int) * 1 * (66180363984828626736927144100000000 : Int) = (58046293177180538735962097229200441 : Int) * 16545090996207156684231786025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK) = N3.frac (58046293177180538735962097229200441) (66180363984828626736927144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66180363984828626736927144100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((964373274107 : Int)-1) * 66180363984828626736927144100000000 < (58046293177180538735962097229200441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28709246200105904615895568287049215 rfl
  have hInt18 : (58046293177180538735962097229200441 : Int) * 1099511627776 ≤ (964373274107 : Int) * 66180363984828626736927144100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37471117784722722121031575812950784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK)) = N3.frac (964373274107) 1099511627776 := root129_rup_cert (964373274107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P02LogUp = N3.frac (964373274107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (964373274107 : Int) * 1099511627776 = (964373274107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P02LogArgument / pow2z q11EdgeS003G027082P02LogK)) = q11EdgeS003G027082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P02LogY_exact : logCoordinate q11EdgeS003G027082P02LogDown = q11EdgeS003G027082P02LogY := by
  have hBridge1 : q11EdgeS003G027082P02LogDown = N3.frac (482186637053) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((482186637053 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67569176835 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P02LogDown - (1 : Rat)) = N3.frac (-67569176835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((482186637053 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1031942450941 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P02LogDown + (1 : Rat)) = N3.frac (1031942450941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-67569176835 : Int) * 549755813888 * (1031942450941 : Int) = (-67569176835 : Int) * 549755813888 * (1031942450941 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P02LogDown - (1 : Rat)) / (q11EdgeS003G027082P02LogDown + (1 : Rat))) = N3.frac (-67569176835) (1031942450941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P02LogDown = ((q11EdgeS003G027082P02LogDown - (1 : Rat)) / (q11EdgeS003G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P02LogDown = N3.frac (-67569176835) (1031942450941) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt23 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-67569176835 : Int) * 1031942450941 = (-67569176835 : Int) * 1031942450941 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P02LogDown = q11EdgeS003G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P02LogH0 : Rat := ((105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652 : Rat) / 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877)
def q11EdgeS003G027082P02LogH1 : Rat := ((99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437 : Rat) / 297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151)
def q11EdgeS003G027082P02LogH2 : Rat := ((93273005725484037535413940934303544272580410166543850815155319113763067232 : Rat) / 464936454733666233787349757686828684552058219755497562306396615250359261785)
def q11EdgeS003G027082P02LogH3 : Rat := ((12515996829466825575591286586764670490269113351271 : Rat) / 87319781160776069604009173943518445945377624904797)
def q11EdgeS003G027082P02LogH4 : Rat := ((11755047785518735615195316 : Rat) / 105425616983357700986762619)
def q11EdgeS003G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P02LogP1 : Rat := ((4565593658159500617225 : Rat) / 1064905222054118191785481)
def q11EdgeS003G027082P02LogP2 : Rat := ((20844645451426250976924531564995155966700625 : Rat) / 1134023131958130774078041220045694103186722401361)
def q11EdgeS003G027082P02LogP3 : Rat := ((95168181079614972330301721445149920899149955265460141234293265625 : Rat) / 1207627155152379828019090279706048531304047324040253408588043156494439641)
def q11EdgeS003G027082P02LogP4 : Rat := ((434499243995665094375450175608493494857342124717042872113745656900114855453848375390625 : Rat) / 1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321)
def q11EdgeS003G027082P02LogP5 : Rat := ((1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625 : Rat) / 1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401)
def q11EdgeS003G027082P02LogP6 : Rat := ((9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625 : Rat) / 1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881)
theorem q11EdgeS003G027082P02LogH6_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 6 0 = q11EdgeS003G027082P02LogH6 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P02LogH5_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 5 1 = q11EdgeS003G027082P02LogH5 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1064905222054118191785481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH6)) = q11EdgeS003G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 5 0 q11EdgeS003G027082P02LogH6 q11EdgeS003G027082P02LogH5 q11EdgeS003G027082P02LogH6_exact hBridge32
theorem q11EdgeS003G027082P02LogH4_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 4 2 = q11EdgeS003G027082P02LogH4 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH4 = N3.frac (11755047785518735615195316) (105425616983357700986762619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11713957442595300109640291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (1 : Int) * (11713957442595300109640291 : Int) = (4565593658159500617225 : Int) * 1064905222054118191785481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH5) = N3.frac (4565593658159500617225) (11713957442595300109640291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11713957442595300109640291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105425616983357700986762619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11713957442595300109640291 + (4565593658159500617225 : Int) * 9) * (105425616983357700986762619 : Int) = (11755047785518735615195316 : Int) * 9 * 11713957442595300109640291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH5)) = N3.frac (11755047785518735615195316) (105425616983357700986762619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105425616983357700986762619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105425616983357700986762619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11755047785518735615195316 : Int) * 105425616983357700986762619 = (11755047785518735615195316 : Int) * 105425616983357700986762619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH5)) = q11EdgeS003G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 4 1 q11EdgeS003G027082P02LogH5 q11EdgeS003G027082P02LogH4 q11EdgeS003G027082P02LogH5_exact hBridge32
theorem q11EdgeS003G027082P02LogH3_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 3 3 = q11EdgeS003G027082P02LogH3 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH3 = N3.frac (12515996829466825575591286586764670490269113351271) (87319781160776069604009173943518445945377624904797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH4 = N3.frac (11755047785518735615195316) (105425616983357700986762619) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105425616983357700986762619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12474254451539438514858453420502635135053946414971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (11755047785518735615195316 : Int) * (12474254451539438514858453420502635135053946414971 : Int) = (5963196846769580104690452323147907887880990900 : Int) * 1064905222054118191785481 * 105425616983357700986762619 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH4) = N3.frac (5963196846769580104690452323147907887880990900) (12474254451539438514858453420502635135053946414971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12474254451539438514858453420502635135053946414971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87319781160776069604009173943518445945377624904797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12474254451539438514858453420502635135053946414971 + (5963196846769580104690452323147907887880990900 : Int) * 7) * (87319781160776069604009173943518445945377624904797 : Int) = (12515996829466825575591286586764670490269113351271 : Int) * 7 * 12474254451539438514858453420502635135053946414971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH4)) = N3.frac (12515996829466825575591286586764670490269113351271) (87319781160776069604009173943518445945377624904797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87319781160776069604009173943518445945377624904797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87319781160776069604009173943518445945377624904797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12515996829466825575591286586764670490269113351271 : Int) * 87319781160776069604009173943518445945377624904797 = (12515996829466825575591286586764670490269113351271 : Int) * 87319781160776069604009173943518445945377624904797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH4)) = q11EdgeS003G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 3 2 q11EdgeS003G027082P02LogH4 q11EdgeS003G027082P02LogH3 q11EdgeS003G027082P02LogH4_exact hBridge32
theorem q11EdgeS003G027082P02LogH2_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 2 4 = q11EdgeS003G027082P02LogH2 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH2 = N3.frac (93273005725484037535413940934303544272580410166543850815155319113763067232) (464936454733666233787349757686828684552058219755497562306396615250359261785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH3 = N3.frac (12515996829466825575591286586764670490269113351271) (87319781160776069604009173943518445945377624904797) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87319781160776069604009173943518445945377624904797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92987290946733246757469951537365736910411643951099512461279323050071852357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (12515996829466825575591286586764670490269113351271 : Int) * (92987290946733246757469951537365736910411643951099512461279323050071852357 : Int) = (57142955750158155588797879387561472433753243088867670775199212738242975 : Int) * 1064905222054118191785481 * 87319781160776069604009173943518445945377624904797 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH3) = N3.frac (57142955750158155588797879387561472433753243088867670775199212738242975) (92987290946733246757469951537365736910411643951099512461279323050071852357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92987290946733246757469951537365736910411643951099512461279323050071852357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464936454733666233787349757686828684552058219755497562306396615250359261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92987290946733246757469951537365736910411643951099512461279323050071852357 + (57142955750158155588797879387561472433753243088867670775199212738242975 : Int) * 5) * (464936454733666233787349757686828684552058219755497562306396615250359261785 : Int) = (93273005725484037535413940934303544272580410166543850815155319113763067232 : Int) * 5 * 92987290946733246757469951537365736910411643951099512461279323050071852357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH3)) = N3.frac (93273005725484037535413940934303544272580410166543850815155319113763067232) (464936454733666233787349757686828684552058219755497562306396615250359261785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464936454733666233787349757686828684552058219755497562306396615250359261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464936454733666233787349757686828684552058219755497562306396615250359261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93273005725484037535413940934303544272580410166543850815155319113763067232 : Int) * 464936454733666233787349757686828684552058219755497562306396615250359261785 = (93273005725484037535413940934303544272580410166543850815155319113763067232 : Int) * 464936454733666233787349757686828684552058219755497562306396615250359261785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH3)) = q11EdgeS003G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 2 3 q11EdgeS003G027082P02LogH3 q11EdgeS003G027082P02LogH2 q11EdgeS003G027082P02LogH3_exact hBridge32
theorem q11EdgeS003G027082P02LogH1_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 1 5 = q11EdgeS003G027082P02LogH1 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH1 = N3.frac (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437) (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH2 = N3.frac (93273005725484037535413940934303544272580410166543850815155319113763067232) (464936454733666233787349757686828684552058219755497562306396615250359261785) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (464936454733666233787349757686828684552058219755497562306396615250359261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (93273005725484037535413940934303544272580410166543850815155319113763067232 : Int) * (99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717 : Int) = (85169328683548942547113100406645289550541290487678603625115732896161686610386772774382634454240 : Int) * 1064905222054118191785481 * 464936454733666233787349757686828684552058219755497562306396615250359261785 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH2) = N3.frac (85169328683548942547113100406645289550541290487678603625115732896161686610386772774382634454240) (99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717 + (85169328683548942547113100406645289550541290487678603625115732896161686610386772774382634454240 : Int) * 3) * (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 : Int) = (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437 : Int) * 3 * 99022651713841862358111949854429568270139663403625567091767070494386473706954943272273414848228717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH2)) = N3.frac (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437) (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437 : Int) * 297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 = (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437 : Int) * 297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH2)) = q11EdgeS003G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 1 4 q11EdgeS003G027082P02LogH2 q11EdgeS003G027082P02LogH1 q11EdgeS003G027082P02LogH2_exact hBridge32
theorem q11EdgeS003G027082P02LogH0_exact : hsum (q11EdgeS003G027082P02LogY ^ 2) 0 6 = q11EdgeS003G027082P02LogH0 := by
  have hBridge1 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt2 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge6 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge8 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P02LogH0 = N3.frac (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652) (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P02LogH1 = N3.frac (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437) (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151) := rfl
  have hInt19 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565593658159500617225 : Int) * (99278159699892509185753289155649504138791287275088602902642417693074958766786103590596562751591437 : Int) * (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) = (151087912106525116989758978967651727587936749324901009728737844730274804823253950709084167895839278213049608184174900775 : Int) * 1064905222054118191785481 * 297067955141525587074335849563288704810418990210876701275301211483159421120864829816820244544686151 := rfl
  have hBridge23 : ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH1) = N3.frac (151087912106525116989758978967651727587936749324901009728737844730274804823253950709084167895839278213049608184174900775) (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 + (151087912106525116989758978967651727587936749324901009728737844730274804823253950709084167895839278213049608184174900775 : Int) * 1) * (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) = (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652 : Int) * 1 * 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH1)) = N3.frac (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652) (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652 : Int) * 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 = (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652 : Int) * 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P02LogY ^ 2) * q11EdgeS003G027082P02LogH1)) = q11EdgeS003G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 0 5 q11EdgeS003G027082P02LogH1 q11EdgeS003G027082P02LogH0 q11EdgeS003G027082P02LogH1_exact hBridge32
theorem q11EdgeS003G027082P02LogP0_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P02LogP0 := by
  have hBridge1 : q11EdgeS003G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P02LogP1_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P02LogP1 := by
  have hBridge1 : q11EdgeS003G027082P02LogP1 = N3.frac (4565593658159500617225) (1064905222054118191785481) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4565593658159500617225 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP0 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4565593658159500617225 : Int) * 1064905222054118191785481 = (4565593658159500617225 : Int) * 1064905222054118191785481 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP0 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 0 q11EdgeS003G027082P02LogP0 q11EdgeS003G027082P02LogP1 q11EdgeS003G027082P02LogP0_exact hBridge19
theorem q11EdgeS003G027082P02LogP2_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P02LogP2 := by
  have hBridge1 : q11EdgeS003G027082P02LogP2 = N3.frac (20844645451426250976924531564995155966700625) (1134023131958130774078041220045694103186722401361) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP1 = N3.frac (4565593658159500617225) (1064905222054118191785481) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1134023131958130774078041220045694103186722401361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4565593658159500617225 : Int) * (4565593658159500617225 : Int) * (1134023131958130774078041220045694103186722401361 : Int) = (20844645451426250976924531564995155966700625 : Int) * 1064905222054118191785481 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP1 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (20844645451426250976924531564995155966700625) (1134023131958130774078041220045694103186722401361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1134023131958130774078041220045694103186722401361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1134023131958130774078041220045694103186722401361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20844645451426250976924531564995155966700625 : Int) * 1134023131958130774078041220045694103186722401361 = (20844645451426250976924531564995155966700625 : Int) * 1134023131958130774078041220045694103186722401361 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP1 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 1 q11EdgeS003G027082P02LogP1 q11EdgeS003G027082P02LogP2 q11EdgeS003G027082P02LogP1_exact hBridge19
theorem q11EdgeS003G027082P02LogP3_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P02LogP3 := by
  have hBridge1 : q11EdgeS003G027082P02LogP3 = N3.frac (95168181079614972330301721445149920899149955265460141234293265625) (1207627155152379828019090279706048531304047324040253408588043156494439641) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP2 = N3.frac (20844645451426250976924531564995155966700625) (1134023131958130774078041220045694103186722401361) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1134023131958130774078041220045694103186722401361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1207627155152379828019090279706048531304047324040253408588043156494439641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20844645451426250976924531564995155966700625 : Int) * (4565593658159500617225 : Int) * (1207627155152379828019090279706048531304047324040253408588043156494439641 : Int) = (95168181079614972330301721445149920899149955265460141234293265625 : Int) * 1134023131958130774078041220045694103186722401361 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP2 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (95168181079614972330301721445149920899149955265460141234293265625) (1207627155152379828019090279706048531304047324040253408588043156494439641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1207627155152379828019090279706048531304047324040253408588043156494439641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1207627155152379828019090279706048531304047324040253408588043156494439641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95168181079614972330301721445149920899149955265460141234293265625 : Int) * 1207627155152379828019090279706048531304047324040253408588043156494439641 = (95168181079614972330301721445149920899149955265460141234293265625 : Int) * 1207627155152379828019090279706048531304047324040253408588043156494439641 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP2 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 2 q11EdgeS003G027082P02LogP2 q11EdgeS003G027082P02LogP3 q11EdgeS003G027082P02LogP2_exact hBridge19
theorem q11EdgeS003G027082P02LogP4_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P02LogP4 := by
  have hBridge1 : q11EdgeS003G027082P02LogP4 = N3.frac (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625) (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP3 = N3.frac (95168181079614972330301721445149920899149955265460141234293265625) (1207627155152379828019090279706048531304047324040253408588043156494439641) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1207627155152379828019090279706048531304047324040253408588043156494439641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95168181079614972330301721445149920899149955265460141234293265625 : Int) * (4565593658159500617225 : Int) * (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 : Int) = (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625 : Int) * 1207627155152379828019090279706048531304047324040253408588043156494439641 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP3 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625) (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625 : Int) * 1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 = (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625 : Int) * 1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP3 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 3 q11EdgeS003G027082P02LogP3 q11EdgeS003G027082P02LogP4 q11EdgeS003G027082P02LogP3_exact hBridge19
theorem q11EdgeS003G027082P02LogP5_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P02LogP5 := by
  have hBridge1 : q11EdgeS003G027082P02LogP5 = N3.frac (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625) (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP4 = N3.frac (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625) (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434499243995665094375450175608493494857342124717042872113745656900114855453848375390625 : Int) * (4565593658159500617225 : Int) * (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 : Int) = (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625 : Int) * 1286008463816128082572882465641942445066748875371760611581390525901123035155259003536018374652321 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP4 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625) (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625 : Int) * 1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 = (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625 : Int) * 1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP4 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 4 q11EdgeS003G027082P02LogP4 q11EdgeS003G027082P02LogP5 q11EdgeS003G027082P02LogP4_exact hBridge19
theorem q11EdgeS003G027082P02LogP6_exact : (q11EdgeS003G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P02LogP6 := by
  have hBridge1 : q11EdgeS003G027082P02LogP6 = N3.frac (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625) (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881) := rfl
  have hBridge2 : q11EdgeS003G027082P02LogP5 = N3.frac (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625) (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401) := rfl
  have hBridge3 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hInt4 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge8 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge10 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge9.trans hBridge8
  have hInt11 : (1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1983746992861706031973631250430396369951726171726519413651983492347137496213908253995321246032618187978515625 : Int) * (4565593658159500617225 : Int) * (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 : Int) = (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625 : Int) * 1369477128723589295635262755874239219098620886794042983686815559213156577273194528834394476439828982455681115411590751401 * 1064905222054118191785481 := rfl
  have hBridge15 : (q11EdgeS003G027082P02LogP5 * (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625) (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625 : Int) * 1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 = (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625 : Int) * 1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 := rfl
  have hBridge19 : (q11EdgeS003G027082P02LogP5 * (q11EdgeS003G027082P02LogY ^ 2)) = q11EdgeS003G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02LogY ^ 2) 5 q11EdgeS003G027082P02LogP5 q11EdgeS003G027082P02LogP6 q11EdgeS003G027082P02LogP5_exact hBridge19
def q11EdgeS003G027082P02LogPositive : QI := ⟨((690026784481 : Rat) / 549755813888), ((345013392241 : Rat) / 274877906944)⟩
theorem q11EdgeS003G027082P02LogPositive_exact : logPos q11EdgeS003G027082P02LogArgument q11EdgeS003G027082P02LogK = q11EdgeS003G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P02LogArgument q11EdgeS003G027082P02LogK q11EdgeS003G027082P02LogDown q11EdgeS003G027082P02LogUp q11EdgeS003G027082P02LogY q11EdgeS003G027082P02LogH0 q11EdgeS003G027082P02LogP6 q11EdgeS003G027082P02LogPositive
    q11EdgeS003G027082P02LogDown_exact q11EdgeS003G027082P02LogUp_exact q11EdgeS003G027082P02LogY_exact q11EdgeS003G027082P02LogH0_exact q11EdgeS003G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02LogDown = N3.frac (482186637053) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082P02LogUp = N3.frac (964373274107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P02LogY = N3.frac (-67569176835) (1031942450941) := rfl
  have hBridge7 : q11EdgeS003G027082P02LogH0 = N3.frac (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652) (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877) := rfl
  have hBridge8 : q11EdgeS003G027082P02LogP6 = N3.frac (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625) (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (482186637053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482186637052 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1031942450941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031942450940 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-67569176835 : Int) * 1 < (0 : Int) * 1031942450941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67569176834 rfl
  have hBridge16 : q11EdgeS003G027082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082P02LogY) = N3.frac (67569176835) (1031942450941) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-67569176835) (1031942450941))
  have hInt18 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-67569176835 : Int) * (105600826823822900880904991181284071598181745032466210753613535904143331254859232670957458853762670927300495494876662758652 : Int) * (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) = (-7135360941581100980344546623962298976186343394567592210573291622756682358745565945376333906052126317008680609276442062454015914226420 : Int) * 1031942450941 * 105449738911716375763915232202316419870593808283141309743884798059413056450035978720248374685866831649087445886692487857877 := rfl
  have hBridge22 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0) = N3.frac (-7135360941581100980344546623962298976186343394567592210573291622756682358745565945376333906052126317008680609276442062454015914226420) (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7135360941581100980344546623962298976186343394567592210573291622756682358745565945376333906052126317008680609276442062454015914226420 : Int) * (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) = (-14270721883162201960689093247924597952372686789135184421146583245513364717491131890752667812104252634017361218552884124908031828452840 : Int) * 1 * 108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) = N3.frac (-14270721883162201960689093247924597952372686789135184421146583245513364717491131890752667812104252634017361218552884124908031828452840) (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1504947045490761406523866452747076327823747038777043496692926228641490338334885890059279520161469048148566925347707548942889489740845858564086425678167007021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67569176835 : Int) * (9056982690002385200418835841361927206446019543695915713227940642159218945543098030442951309700955071174521461219240567226806640625 : Int) * (1504947045490761406523866452747076327823747038777043496692926228641490338334885890059279520161469048148566925347707548942889489740845858564086425678167007021 : Int) = (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 1031942450941 * 1458363345861430061403386172326266779377793790130970520865463930190185295726444364005662693333470731552685875996893179101037086134764550592208881 := rfl
  have hBridge32 : ((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) = N3.frac (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875) (1504947045490761406523866452747076327823747038777043496692926228641490338334885890059279520161469048148566925347707548942889489740845858564086425678167007021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1031942450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-67569176835 : Int) * (-67569176835 : Int) * (1064905222054118191785481 : Int) = (4565593658159500617225 : Int) * 1031942450941 * 1031942450941 := rfl
  have hBridge37 : (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) = N3.frac (4565593658159500617225) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082P02LogY ^ 2) = (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogY) := pow_two q11EdgeS003G027082P02LogY
  have hBridge39 : (q11EdgeS003G027082P02LogY ^ 2) = N3.frac (4565593658159500617225) (1064905222054118191785481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1064905222054118191785481 - (4565593658159500617225 : Int) * 1) * (1064905222054118191785481 : Int) = (1060339628395958691168256 : Int) * 1 * 1064905222054118191785481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2)) = N3.frac (1060339628395958691168256) (1064905222054118191785481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1504947045490761406523866452747076327823747038777043496692926228641490338334885890059279520161469048148566925347707548942889489740845858564086425678167007021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1064905222054118191785481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1498494849985977491956774653078810597529294709509490959078385763902116734081747300639592238709234684907152763353905482587476498545954065967522593447708983296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1060339628395958691168256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 1064905222054118191785481 * (1498494849985977491956774653078810597529294709509490959078385763902116734081747300639592238709234684907152763353905482587476498545954065967522593447708983296 : Int) = (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 1504947045490761406523866452747076327823747038777043496692926228641490338334885890059279520161469048148566925347707548942889489740845858564086425678167007021 * (1060339628395958691168256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))) = N3.frac (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875) (1498494849985977491956774653078810597529294709509490959078385763902116734081747300639592238709234684907152763353905482587476498545954065967522593447708983296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1498494849985977491956774653078810597529294709509490959078385763902116734081747300639592238709234684907152763353905482587476498545954065967522593447708983296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * (749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 : Int) = (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 1 * 1498494849985977491956774653078810597529294709509490959078385763902116734081747300639592238709234684907152763353905482587476498545954065967522593447708983296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2)))) = N3.frac (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875) (749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G027082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G027082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((964373274107 : Int) * 549755813888 - (482186637053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (964373274106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (482186637053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (964373274106 : Int) = (1 : Int) * 1099511627776 * (482186637053 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) / q11EdgeS003G027082P02LogDown) = N3.frac (1) (964373274106) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14270721883162201960689093247924597952372686789135184421146583245513364717491131890752667812104252634017361218552884124908031828452840 : Int) * 749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 - (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257) * (476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776 : Int) = (-62528148506340410303149770675043561103411063492098968414772285304026010558054882240318796154877520728014995924097454460357227384615182227811159534587888495 : Int) * 108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 * 749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) = N3.frac (-62528148506340410303149770675043561103411063492098968414772285304026010558054882240318796154877520728014995924097454460357227384615182227811159534587888495) (476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62528148506340410303149770675043561103411063492098968414772285304026010558054882240318796154877520728014995924097454460357227384615182227811159534587888495 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776) * (227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000 : Int) = (285362448644200454641029353801920140666796922277278393439759585281596425132483489274966268104864653298472687349316231535965046258959716466177292138579568759230547002885317 : Int) * 476793815904629201986246480525076099213866498480292577888577288514309869935101413839870257771120127015912242885333562641469794991894475535120825187907403776 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogK : Rat) * L2.lo)) = N3.frac (285362448644200454641029353801920140666796922277278393439759585281596425132483489274966268104864653298472687349316231535965046258959716466177292138579568759230547002885317) (227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14270721883162201960689093247924597952372686789135184421146583245513364717491131890752667812104252634017361218552884124908031828452840 : Int) * 749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 + (611972864972305152178887235029820066648748646429855338294353869912939721156883825932739990424478684172581251759625460591353803452742919921875 : Int) * 108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257) * (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) = (-687809633569735945714537865153348667716231280932155570081445120369549995184424923487410561330089669648299012463493582926404866474318725552674416479587867195 : Int) * 108818062023645134826860415905021535498869008572763910467749323496181550008946116588204828357605119205097527754347154896030474252912257 * 749247424992988745978387326539405298764647354754745479539192881951058367040873650319796119354617342453576381676952741293738249272977032983761296723854491648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) = N3.frac (-687809633569735945714537865153348667716231280932155570081445120369549995184424923487410561330089669648299012463493582926404866474318725552674416479587867195) (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964373274106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-687809633569735945714537865153348667716231280932155570081445120369549995184424923487410561330089669648299012463493582926404866474318725552674416479587867195 : Int) * 964373274106 + (1 : Int) * 5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536) * (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) = (-687809633564297458236944783753600291178991708718123914089497895563288986810406315334194420784081898452427508406846887383767794740685594880550743152198228539 : Int) * 5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 * 964373274106 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) / q11EdgeS003G027082P02LogDown)) = N3.frac (-687809633564297458236944783753600291178991708718123914089497895563288986810406315334194420784081898452427508406846887383767794740685594880550743152198228539) (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-687809633564297458236944783753600291178991708718123914089497895563288986810406315334194420784081898452427508406846887383767794740685594880550743152198228539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536) * (2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000 : Int) = (3138986935088802359329689055848231038397992564625999795725091904384965483567983746126337911621726680753898199963147794749138656352199320018161484437542362678484496757640073 : Int) * 5244731974950921221848711285775837091352531483283218356774350173657408569286115552238572835482321397175034671738669189056167744910839230886329077066981441536 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) / q11EdgeS003G027082P02LogDown)) + ((q11EdgeS003G027082P02LogK : Rat) * L2.hi)) = N3.frac (3138986935088802359329689055848231038397992564625999795725091904384965483567983746126337911621726680753898199963147794749138656352199320018161484437542362678484496757640073) (2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1380053568962 : Int) * 227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000 ≤ (285362448644200454641029353801920140666796922277278393439759585281596425132483489274966268104864653298472687349316231535965046258959716466177292138579568759230547002885317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65349251484843432207361525548533418716703045653871857600882695920751580769957738051295078645548311342841096860571572954569755154763067383356493952639360405313063319764992 rfl
  have hInt115 : (285362448644200454641029353801920140666796922277278393439759585281596425132483489274966268104864653298472687349316231535965046258959716466177292138579568759230547002885317 : Int) * 1099511627776 < ((1380053568962 : Int)+1) * 227353008224787331574557533514535951239522217979570664352692264802126822440672594947753075490531981952625390474955350228056809898326146857796108812288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162003756739943899367196007966002532522819172325698806751809568881375241670714856896457996844983670609784293614383777273487054743563079474439614859648639594686936680235007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogK : Rat) * L2.lo))) = N3.frac (1380053568962) 1099511627776 := root129_rdn_cert (1380053568962 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1380053568964 : Int)-1) * 2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000 < (3138986935088802359329689055848231038397992564625999795725091904384965483567983746126337911621726680753898199963147794749138656352199320018161484437542362678484496757640073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073784304424467042169015823480977664636346062850163601508701655199846195515873920974671022127767858807410764174608378216491271071607560059251265586656362773030828557467647 rfl
  have hInt119 : (3138986935088802359329689055848231038397992564625999795725091904384965483567983746126337911621726680753898199963147794749138656352199320018161484437542362678484496757640073 : Int) * 1099511627776 ≤ (1380053568964 : Int) * 2500883090472660647320132868659895463634744397775277307879614912823395046847398544425283830395851801478879295224508852508624908881587615435757196935168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427098786048193605151117045178917798998398334925113706370913257623548851331524623450612808268083942671468531049900474292133637809980055376505931348511637226969171442532352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) / q11EdgeS003G027082P02LogDown)) + ((q11EdgeS003G027082P02LogK : Rat) * L2.hi))) = N3.frac (1380053568964) 1099511627776 := root129_rup_cert (1380053568964 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082P02LogPositive.lo = N3.frac (690026784481) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G027082P02LogPositive.hi = N3.frac (345013392241) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1380053568962 : Int) * 549755813888 = (690026784481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogK : Rat) * L2.lo))) = q11EdgeS003G027082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1380053568964 : Int) * 274877906944 = (345013392241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082P02LogY * q11EdgeS003G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P02LogY) * q11EdgeS003G027082P02LogP6) / ((1 : Rat) - (q11EdgeS003G027082P02LogY ^ 2))))) + ((q11EdgeS003G027082P02LogUp - q11EdgeS003G027082P02LogDown) / q11EdgeS003G027082P02LogDown)) + ((q11EdgeS003G027082P02LogK : Rat) * L2.hi))) = q11EdgeS003G027082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082P02LogValue : QI := ⟨((690026784481 : Rat) / 549755813888), ((345013392241 : Rat) / 274877906944)⟩
theorem q11EdgeS003G027082P02LogValue_exact : logI q11EdgeS003G027082P02LogArgument = q11EdgeS003G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P02LogArgument q11EdgeS003G027082P02LogK q11EdgeS003G027082P02LogPositive q11EdgeS003G027082P02LogValue q11EdgeS003G027082P02LogK_exact q11EdgeS003G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02LogArgument = N3.frac (58046293177180538735962097229200441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (58046293177180538735962097229200441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58046293177180538735962097229200440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P02LogPositive.lo = N3.frac (690026784481) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G027082P02LogPositive.hi = N3.frac (345013392241) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G027082P02LogValue.lo = N3.frac (690026784481) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G027082P02LogValue.hi = N3.frac (345013392241) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (690026784481 : Int) * 549755813888 = (690026784481 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G027082P02LogPositive.lo = q11EdgeS003G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (345013392241 : Int) * 274877906944 = (345013392241 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G027082P02LogPositive.hi = q11EdgeS003G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P02AtanMagnitude : Rat := ((235941254828806229 : Rat) / 48764920250000000)
def q11EdgeS003G027082P02AtanReduced : Rat := ((48764920250000000 : Rat) / 235941254828806229)
def q11EdgeS003G027082P02AtanRatio : Rat := ((-40881573828806229 : Rat) / 992529939565224916)
def q11EdgeS003G027082P02AtanDown : Rat := ((-22644035205 : Rat) / 549755813888)
def q11EdgeS003G027082P02AtanUp : Rat := ((-45288070409 : Rat) / 1099511627776)
def q11EdgeS003G027082P02AtanIndex : Nat := 1
theorem q11EdgeS003G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P02AtanArgument = q11EdgeS003G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P02AtanArgument = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (235941254828806229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235941254828806229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P02AtanMagnitude = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (235941254828806229 : Int) * 48764920250000000 = (235941254828806229 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082P02AtanArgument = q11EdgeS003G027082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P02AtanMagnitude = q11EdgeS003G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P02AtanMagnitude = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (235941254828806229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187176334578806228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (235941254828806229 : Int) = (48764920250000000 : Int) * 1 * (235941254828806229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P02AtanMagnitude) = N3.frac (48764920250000000) (235941254828806229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P02AtanReduced = N3.frac (48764920250000000) (235941254828806229) := rfl
  have hInt14 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 235941254828806229 = (48764920250000000 : Int) * 235941254828806229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P02AtanMagnitude) = q11EdgeS003G027082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P02AtanIndex_exact : atIdx q11EdgeS003G027082P02AtanReduced = q11EdgeS003G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P02AtanReduced = N3.frac (48764920250000000) (235941254828806229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (235941254828806229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235941254828806228 rfl
  have hInt12 : (1 : Int) * 235941254828806229 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154178107171193771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (235941254828806229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235941254828806228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 235941254828806229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317704402486418686 rfl
  have hBridge25 : q11EdgeS003G027082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P02AtanIndex]
theorem q11EdgeS003G027082P02AtanRatio_exact : (q11EdgeS003G027082P02AtanReduced - (q11EdgeS003G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P02AtanReduced * ((q11EdgeS003G027082P02AtanIndex : Rat) / 4)) = q11EdgeS003G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P02AtanReduced = N3.frac (48764920250000000) (235941254828806229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943765019315224916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 235941254828806229) * (943765019315224916 : Int) = (-40881573828806229 : Int) * 235941254828806229 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P02AtanReduced - ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40881573828806229) (943765019315224916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (235941254828806229 : Int) = (12191230062500000 : Int) * 235941254828806229 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P02AtanReduced * ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (235941254828806229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 235941254828806229 + (12191230062500000 : Int) * 1) * (235941254828806229 : Int) = (248132484891306229 : Int) * 1 * 235941254828806229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P02AtanReduced * ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (248132484891306229) (235941254828806229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943765019315224916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (235941254828806229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (992529939565224916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (248132484891306229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40881573828806229 : Int) * 235941254828806229 * (992529939565224916 : Int) = (-40881573828806229 : Int) * 943765019315224916 * (248132484891306229 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P02AtanReduced - ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P02AtanReduced * ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40881573828806229) (992529939565224916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P02AtanRatio = N3.frac (-40881573828806229) (992529939565224916) := rfl
  have hInt35 : (992529939565224916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (992529939565224916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40881573828806229 : Int) * 992529939565224916 = (-40881573828806229 : Int) * 992529939565224916 := rfl
  have hBridge38 : ((q11EdgeS003G027082P02AtanReduced - ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P02AtanReduced * ((q11EdgeS003G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P02AtanDown_exact : rdn q11EdgeS003G027082P02AtanRatio = q11EdgeS003G027082P02AtanDown := by
  have hBridge1 : q11EdgeS003G027082P02AtanRatio = N3.frac (-40881573828806229) (992529939565224916) := rfl
  have hInt2 : 0 < (992529939565224916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45288070410 : Int) * 992529939565224916 ≤ (-40881573828806229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507493176616118856 rfl
  have hInt4 : (-40881573828806229 : Int) * 1099511627776 < ((-45288070410 : Int)+1) * 992529939565224916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485036762949106059 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P02AtanRatio) = N3.frac (-45288070410) 1099511627776 := root129_rdn_cert (-45288070410 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45288070410 : Int) * 549755813888 = (-22644035205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P02AtanRatio) = q11EdgeS003G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P02AtanUp_exact : rup q11EdgeS003G027082P02AtanRatio = q11EdgeS003G027082P02AtanUp := by
  have hBridge1 : q11EdgeS003G027082P02AtanRatio = N3.frac (-40881573828806229) (992529939565224916) := rfl
  have hInt2 : 0 < (992529939565224916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45288070409 : Int)-1) * 992529939565224916 < (-40881573828806229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507493176616118855 rfl
  have hInt4 : (-40881573828806229 : Int) * 1099511627776 ≤ (-45288070409 : Int) * 992529939565224916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485036762949106060 rfl
  have hBridge5 : (rup q11EdgeS003G027082P02AtanRatio) = N3.frac (-45288070409) 1099511627776 := root129_rup_cert (-45288070409 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P02AtanUp = N3.frac (-45288070409) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45288070409 : Int) * 1099511627776 = (-45288070409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P02AtanRatio) = q11EdgeS003G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P02AtanH0 : Rat := ((17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843 : Rat) / (7 * 2 ^ 390))
def q11EdgeS003G027082P02AtanH1 : Rat := ((58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127 : Rat) / (21 * 2 ^ 312))
def q11EdgeS003G027082P02AtanH2 : Rat := ((193015022431107628186717127643454516441314499858431865309190178707287663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS003G027082P02AtanH3 : Rat := ((91223487511620887679949191233156545786486020261 : Rat) / (7 * 2 ^ 156))
def q11EdgeS003G027082P02AtanH4 : Rat := ((301811930269722065083069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P02AtanP1 : Rat := ((512752330365279392025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G027082P02AtanP2 : Rat := ((262914952295024618857033370738153633600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G027082P02AtanP3 : Rat := ((134810254477150134654914268942246595585055942958930911660015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G027082P02AtanP4 : Rat := ((69124272140295071098269972791777544658526324205474203282348542510305741002000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G027082P02AtanP5 : Rat := ((35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G027082P02AtanP6 : Rat := ((18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G027082P02AtanH6_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 6 0 = q11EdgeS003G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P02AtanH5_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 5 1 = q11EdgeS003G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-512752330365279392025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH6)) = q11EdgeS003G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 5 0 q11EdgeS003G027082P02AtanH6 q11EdgeS003G027082P02AtanH5 q11EdgeS003G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5125d04009e3748 : q11EdgeS003G027082P02AtanH4 = N3.frac (301811930269722065083069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanH4_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 4 2 = q11EdgeS003G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH4 = N3.frac (301811930269722065083069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5125d04009e3748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-512752330365279392025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-46613848215025399275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH5) = N3.frac (-46613848215025399275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-46613848215025399275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301811930269722065083069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH5)) = N3.frac (301811930269722065083069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301811930269722065083069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301811930269722065083069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH5)) = q11EdgeS003G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 4 1 q11EdgeS003G027082P02AtanH5 q11EdgeS003G027082P02AtanH4 q11EdgeS003G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5b4ebd8abd87557 : q11EdgeS003G027082P02AtanH3 = N3.frac (91223487511620887679949191233156545786486020261) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanH3_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 3 3 = q11EdgeS003G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH3 = N3.frac (91223487511620887679949191233156545786486020261) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5b4ebd8abd87557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH4 = N3.frac (301811930269722065083069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5125d04009e3748
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-512752330365279392025 : Int) * (301811930269722065083069 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-17194974508649243968730115944448991715680525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH4) = N3.frac (-17194974508649243968730115944448991715680525) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-17194974508649243968730115944448991715680525 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91223487511620887679949191233156545786486020261 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH4)) = N3.frac (91223487511620887679949191233156545786486020261) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91223487511620887679949191233156545786486020261 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91223487511620887679949191233156545786486020261 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH4)) = q11EdgeS003G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 3 2 q11EdgeS003G027082P02AtanH4 q11EdgeS003G027082P02AtanH3 q11EdgeS003G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41803993da3eb774 : q11EdgeS003G027082P02AtanH2 = N3.frac (193015022431107628186717127643454516441314499858431865309190178707287663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanH2_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 2 4 = q11EdgeS003G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH2 = N3.frac (193015022431107628186717127643454516441314499858431865309190178707287663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41803993da3eb774
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH3 = N3.frac (91223487511620887679949191233156545786486020261) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5b4ebd8abd87557
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-512752330365279392025 : Int) * (91223487511620887679949191233156545786486020261 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-46775055805631572291207300060439245463310272467791647072099911818525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH3) = N3.frac (-46775055805631572291207300060439245463310272467791647072099911818525) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-46775055805631572291207300060439245463310272467791647072099911818525 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193015022431107628186717127643454516441314499858431865309190178707287663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH3)) = N3.frac (193015022431107628186717127643454516441314499858431865309190178707287663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193015022431107628186717127643454516441314499858431865309190178707287663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193015022431107628186717127643454516441314499858431865309190178707287663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH3)) = q11EdgeS003G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 2 3 q11EdgeS003G027082P02AtanH3 q11EdgeS003G027082P02AtanH2 q11EdgeS003G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df248a5a512952c8 : q11EdgeS003G027082P02AtanH1 = N3.frac (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanH1_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 1 5 = q11EdgeS003G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH1 = N3.frac (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df248a5a512952c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH2 = N3.frac (193015022431107628186717127643454516441314499858431865309190178707287663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41803993da3eb774
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-512752330365279392025 : Int) * (193015022431107628186717127643454516441314499858431865309190178707287663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-19793780509411422175767922824294499624112540960323867236727674975061162861360785595484617515 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH2) = N3.frac (-19793780509411422175767922824294499624112540960323867236727674975061162861360785595484617515) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-19793780509411422175767922824294499624112540960323867236727674975061162861360785595484617515 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH2)) = N3.frac (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH2)) = q11EdgeS003G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 1 4 q11EdgeS003G027082P02AtanH2 q11EdgeS003G027082P02AtanH1 q11EdgeS003G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6868bf635444c853 : q11EdgeS003G027082P02AtanH0 = N3.frac (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanH0_exact : hsum (-q11EdgeS003G027082P02AtanDown ^ 2) 0 6 = q11EdgeS003G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge8 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (-512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P02AtanH0 = N3.frac (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6868bf635444c853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P02AtanH1 = N3.frac (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df248a5a512952c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-512752330365279392025 : Int) * (58346514171934150798961571009600807134795364160308752576529235938963637138230307682903915712127 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-9972437036783345217413686679270872295990931771514713082091641606088031438774846574487120540785519107909198493195725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH1) = N3.frac (-9972437036783345217413686679270872295990931771514713082091641606088031438774846574487120540785519107909198493195725) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-9972437036783345217413686679270872295990931771514713082091641606088031438774846574487120540785519107909198493195725 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH1)) = N3.frac (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P02AtanDown ^ 2)) * q11EdgeS003G027082P02AtanH1)) = q11EdgeS003G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P02AtanDown ^ 2) 0 5 q11EdgeS003G027082P02AtanH1 q11EdgeS003G027082P02AtanH0 q11EdgeS003G027082P02AtanH1_exact hBridge33
theorem q11EdgeS003G027082P02AtanP0_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e49c969c1b44151b : q11EdgeS003G027082P02AtanP1 = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP1_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP1 = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e49c969c1b44151b
  have hBridge2 : q11EdgeS003G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP0 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512752330365279392025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (512752330365279392025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP0 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 0 q11EdgeS003G027082P02AtanP0 q11EdgeS003G027082P02AtanP1 q11EdgeS003G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06b843e340063729 : q11EdgeS003G027082P02AtanP2 = N3.frac (262914952295024618857033370738153633600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP2_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP2 = N3.frac (262914952295024618857033370738153633600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06b843e340063729
  have hBridge2 : q11EdgeS003G027082P02AtanP1 = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e49c969c1b44151b
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512752330365279392025 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (262914952295024618857033370738153633600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP1 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (262914952295024618857033370738153633600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262914952295024618857033370738153633600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (262914952295024618857033370738153633600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP1 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 1 q11EdgeS003G027082P02AtanP1 q11EdgeS003G027082P02AtanP2 q11EdgeS003G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_441e389dd7bb9898 : q11EdgeS003G027082P02AtanP3 = N3.frac (134810254477150134654914268942246595585055942958930911660015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP3_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP3 = N3.frac (134810254477150134654914268942246595585055942958930911660015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_441e389dd7bb9898
  have hBridge2 : q11EdgeS003G027082P02AtanP2 = N3.frac (262914952295024618857033370738153633600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06b843e340063729
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262914952295024618857033370738153633600625 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (134810254477150134654914268942246595585055942958930911660015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP2 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (134810254477150134654914268942246595585055942958930911660015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134810254477150134654914268942246595585055942958930911660015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (134810254477150134654914268942246595585055942958930911660015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP2 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 2 q11EdgeS003G027082P02AtanP2 q11EdgeS003G027082P02AtanP3 q11EdgeS003G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd3391117468e99d : q11EdgeS003G027082P02AtanP4 = N3.frac (69124272140295071098269972791777544658526324205474203282348542510305741002000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP4_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP4 = N3.frac (69124272140295071098269972791777544658526324205474203282348542510305741002000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd3391117468e99d
  have hBridge2 : q11EdgeS003G027082P02AtanP3 = N3.frac (134810254477150134654914268942246595585055942958930911660015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_441e389dd7bb9898
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134810254477150134654914268942246595585055942958930911660015625 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (69124272140295071098269972791777544658526324205474203282348542510305741002000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP3 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (69124272140295071098269972791777544658526324205474203282348542510305741002000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69124272140295071098269972791777544658526324205474203282348542510305741002000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (69124272140295071098269972791777544658526324205474203282348542510305741002000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP3 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 3 q11EdgeS003G027082P02AtanP3 q11EdgeS003G027082P02AtanP4 q11EdgeS003G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6a4a57eda602905 : q11EdgeS003G027082P02AtanP5 = N3.frac (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP5_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP5 = N3.frac (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6a4a57eda602905
  have hBridge2 : q11EdgeS003G027082P02AtanP4 = N3.frac (69124272140295071098269972791777544658526324205474203282348542510305741002000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd3391117468e99d
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69124272140295071098269972791777544658526324205474203282348542510305741002000390625 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP4 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP4 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 4 q11EdgeS003G027082P02AtanP4 q11EdgeS003G027082P02AtanP5 q11EdgeS003G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ecb4f96c9c1b9236 : q11EdgeS003G027082P02AtanP6 = N3.frac (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanP6_exact : (q11EdgeS003G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P02AtanP6 = N3.frac (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecb4f96c9c1b9236
  have hBridge2 : q11EdgeS003G027082P02AtanP5 = N3.frac (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6a4a57eda602905
  have hBridge3 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22644035205 : Int) * (-22644035205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512752330365279392025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P02AtanDown ^ 2) = (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanDown) := pow_two q11EdgeS003G027082P02AtanDown
  have hBridge10 : (q11EdgeS003G027082P02AtanDown ^ 2) = N3.frac (512752330365279392025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35443631624740056694731216592900745556032220534606078426151521196060852733461583323956723246312509765625 : Int) * (512752330365279392025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P02AtanP5 * (q11EdgeS003G027082P02AtanDown ^ 2)) = N3.frac (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P02AtanP5 * (q11EdgeS003G027082P02AtanDown ^ 2)) = q11EdgeS003G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P02AtanDown ^ 2) 5 q11EdgeS003G027082P02AtanP5 q11EdgeS003G027082P02AtanP6 q11EdgeS003G027082P02AtanP5_exact hBridge19
def q11EdgeS003G027082P02AtanSeries : QI := ⟨((-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555 : Rat) / (91 * 2 ^ 507)), ((-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS003G027082P02AtanShifted : QI := ⟨((3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753 : Rat) / (43392181396484375 * 2 ^ 507)), ((3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS003G027082P02AtanPositive : QI := ⟨((24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Rat) / (43392181396484375 * 2 ^ 507)), ((24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS003G027082P02AtanValue : QI := ⟨((1503014422725 : Rat) / 1099511627776), ((1503014422727 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f72e7e081971648 : q11EdgeS003G027082P02AtanSeries.lo = N3.frac (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df28e0432fbdfdbb : q11EdgeS003G027082P02AtanSeries.hi = N3.frac (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanSeries_exact : atser q11EdgeS003G027082P02AtanRatio = q11EdgeS003G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P02AtanRatio q11EdgeS003G027082P02AtanDown q11EdgeS003G027082P02AtanUp q11EdgeS003G027082P02AtanH0 q11EdgeS003G027082P02AtanP6 q11EdgeS003G027082P02AtanSeries
    q11EdgeS003G027082P02AtanDown_exact q11EdgeS003G027082P02AtanUp_exact q11EdgeS003G027082P02AtanH0_exact q11EdgeS003G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02AtanDown = N3.frac (-22644035205) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082P02AtanUp = N3.frac (-45288070409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P02AtanH0 = N3.frac (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6868bf635444c853
  have hBridge7 : q11EdgeS003G027082P02AtanP6 = N3.frac (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecb4f96c9c1b9236
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22644035205 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22644035204 rfl
  have hBridge11 : q11EdgeS003G027082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-22644035205 : Int) * (17642126338947943341883596278185068112379732261397005394158743803495995322191975507339104161647656687973460141164257843 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (-399488929910194991695957505135229655842049553655548052626905496044938920152230411156684410509511548848224731542187724284589362815 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) = N3.frac (-399488929910194991695957505135229655842049553655548052626905496044938920152230411156684410509511548848224731542187724284589362815) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082P02AtanDown) = N3.frac (22644035205) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22644035205) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22644035205 : Int) * (18173804712193977925598640889859968560436042902069782433363554226698685583895304926229861193980693775296190546589375244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) = N3.frac (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat)) = N3.frac (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-399488929910194991695957505135229655842049553655548052626905496044938920152230411156684410509511548848224731542187724284589362815 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) - (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat))) = N3.frac (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-399488929910194991695957505135229655842049553655548052626905496044938920152230411156684410509511548848224731542187724284589362815 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (411528273711715328936248495010141655602706925625358520787774888473291587288951265783758904798762163938131298039358005707275782470703125 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-1569595566560624288381545111746782910805375890281623668873974650951451959919671478344044949370595429655050596040703740547853652656299819612152336432125805 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) + (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat))) = N3.frac (-1569595566560624288381545111746782910805375890281623668873974650951451959919671478344044949370595429655050596040703740547853652656299819612152336432125805) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45288070409 : Int) * 549755813888 - (-22644035205 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G027082P02AtanUp - q11EdgeS003G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-1569595566560624288381545111746782910805375890281623668873974650951451959919671478344044949370595429655050596040703740547853652656299819612152336432125805 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 507 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357 : Int) * ((91 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) + (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P02AtanUp - q11EdgeS003G027082P02AtanDown)) = N3.frac (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082P02AtanSeries.lo = N3.frac (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f72e7e081971648
  have hBridge53 : q11EdgeS003G027082P02AtanSeries.hi = N3.frac (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df28e0432fbdfdbb
  have hInt54 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) - (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat))) = q11EdgeS003G027082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082P02AtanDown * q11EdgeS003G027082P02AtanH0) + (((-q11EdgeS003G027082P02AtanDown) * q11EdgeS003G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P02AtanUp - q11EdgeS003G027082P02AtanDown)) = q11EdgeS003G027082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_801bee6e65584feb : q11EdgeS003G027082P02AtanShifted.lo = N3.frac (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddc1102d11fca570 : q11EdgeS003G027082P02AtanShifted.hi = N3.frac (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanShifted_exact : atanS q11EdgeS003G027082P02AtanReduced = q11EdgeS003G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P02AtanReduced q11EdgeS003G027082P02AtanRatio q11EdgeS003G027082P02AtanIndex q11EdgeS003G027082P02AtanSeries q11EdgeS003G027082P02AtanShifted
    q11EdgeS003G027082P02AtanIndex_exact q11EdgeS003G027082P02AtanRatio_exact q11EdgeS003G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P02AtanSeries.lo = N3.frac (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f72e7e081971648
  have hBridge9 : q11EdgeS003G027082P02AtanSeries.hi = N3.frac (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df28e0432fbdfdbb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (-1569595566560624294142940943710797515912854820423606847311871609706471250948519916970127171415913150627675263223374035681691825207311899514013291021969555 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753 : Int) * 1000000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P02AtanSeries.lo) = N3.frac (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (-1569595566525946661662947053512441437671687153242668293998179683333265523966801748335182806861934802777758387864978124003414199203725873593253992442517357 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551 : Int) * 1000000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P02AtanSeries.hi) = N3.frac (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P02AtanShifted.lo = N3.frac (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_801bee6e65584feb
  have hBridge21 : q11EdgeS003G027082P02AtanShifted.hi = N3.frac (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddc1102d11fca570
  have hInt22 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P02AtanSeries.lo) = q11EdgeS003G027082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P02AtanSeries.hi) = q11EdgeS003G027082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cbb665ab981dc513 : q11EdgeS003G027082P02AtanPositive.lo = N3.frac (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b1cdb0a327aaca2 : q11EdgeS003G027082P02AtanPositive.hi = N3.frac (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P02AtanPositive_exact : atanP q11EdgeS003G027082P02AtanMagnitude = q11EdgeS003G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P02AtanMagnitude q11EdgeS003G027082P02AtanReduced q11EdgeS003G027082P02AtanShifted q11EdgeS003G027082P02AtanPositive
    q11EdgeS003G027082P02AtanReduced_exact q11EdgeS003G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02AtanMagnitude = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (235941254828806229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187176334578806228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P02AtanShifted.lo = N3.frac (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_801bee6e65584feb
  have hBridge24 : q11EdgeS003G027082P02AtanShifted.hi = N3.frac (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddc1102d11fca570
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (3705531154957835236695874170967110048710618502057665541965723561312313830058022791861734583818503266488482664684242129755005445976921131572726679289802828976627798949551 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P02AtanShifted.hi) = N3.frac (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (3705531154941299652934539371295982443632400550112248946905503405845363907344971508814005140518722589513004713906606472004272698805031986038692892617236823214255619260753 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P02AtanShifted.lo) = N3.frac (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P02AtanPositive.lo = N3.frac (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbb665ab981dc513
  have hBridge46 : q11EdgeS003G027082P02AtanPositive.hi = N3.frac (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b1cdb0a327aaca2
  have hInt47 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P02AtanShifted.hi) = q11EdgeS003G027082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P02AtanShifted.lo) = q11EdgeS003G027082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P02AtanValue_exact : atanI q11EdgeS003G027082P02AtanArgument = q11EdgeS003G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P02AtanArgument q11EdgeS003G027082P02AtanMagnitude q11EdgeS003G027082P02AtanPositive q11EdgeS003G027082P02AtanValue
    q11EdgeS003G027082P02AtanMagnitude_exact q11EdgeS003G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02AtanArgument = N3.frac (235941254828806229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (235941254828806229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235941254828806229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P02AtanPositive.lo = N3.frac (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbb665ab981dc513
  have hBridge10 : q11EdgeS003G027082P02AtanPositive.hi = N3.frac (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b1cdb0a327aaca2
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1503014422725 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8542105776238004946053052065817972670193670639603338462162420058747776585953117894886611016674282730549029460148045416824229699832032465643768904281379312747786948050944 rfl
  have hInt13 : (24853216697665686269840397515459409118707499215562785252462669656353377697256999566251386307343960422509254504366930108262658024000849858857828595107755449293728251461969 : Int) * 1099511627776 < ((1503014422725 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9638957780802333809513370200497427894486164943277453520441310074110388420933197076694051727567494509485802586703026754918859310524142507980065080742620687252213051949055 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P02AtanPositive.lo) = N3.frac (1503014422725) 1099511627776 := root129_rdn_cert (1503014422725 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1503014422727 : Int)-1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) < (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8542108936800738398904689778598951884948866637271628332035111578777409928382626176959969276435979953659962803935001238653196857647603229029992971756888305433876273037311 rfl
  have hInt17 : (24853216697682221853692637632915738417563549278839778850346288989734731579883069499963406575678172674342635768865774652213564931406994365250577826832102329924219601075887 : Int) * 1099511627776 ≤ (1503014422727 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9638954620239600356661732487716448679730968945609163650568618554080755078503688794620693467805797286374869242916070933089892152708571744593841013267111694566123726962688 rfl
  have hBridge18 : (rup q11EdgeS003G027082P02AtanPositive.hi) = N3.frac (1503014422727) 1099511627776 := root129_rup_cert (1503014422727 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P02AtanValue.lo = N3.frac (1503014422725) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082P02AtanValue.hi = N3.frac (1503014422727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1503014422725 : Int) * 1099511627776 = (1503014422725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P02AtanPositive.lo) = q11EdgeS003G027082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1503014422727 : Int) * 1099511627776 = (1503014422727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P02AtanPositive.hi) = q11EdgeS003G027082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P02 : EV := ⟨⟨((-181298314609 : Rat) / 1099511627776), ((-181298314605 : Rat) / 1099511627776)⟩, ⟨((690026784481 : Rat) / 1099511627776), ((345013392241 : Rat) / 549755813888)⟩, ⟨((1503014422725 : Rat) / 1099511627776), ((1503014422727 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082P02AtU_exact : edge q11EdgeS003G027082P02U q11EdgeS003G027082Y = q11EdgeS003G027082P02 := by
  refine q11Edge082_exact q11EdgeS003G027082P02U q11EdgeS003G027082Y q11EdgeS003G027082P02LogArgument q11EdgeS003G027082P02AtanArgument q11EdgeS003G027082P02LogValue q11EdgeS003G027082P02AtanValue q11EdgeS003G027082P02
    q11EdgeS003G027082P02LogArgument_exact q11EdgeS003G027082P02AtanArgument_exact q11EdgeS003G027082P02LogValue_exact q11EdgeS003G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P02U = N3.frac (235941254828806229) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (235941254828806229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235941254828806229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P02LogValue.lo = N3.frac (690026784481) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G027082P02LogValue.hi = N3.frac (345013392241) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (690026784481 : Int) * (1099511627776 : Int) = (690026784481 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) = N3.frac (690026784481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (345013392241 : Int) * (549755813888 : Int) = (345013392241 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) = N3.frac (345013392241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P02AtanValue.lo = N3.frac (1503014422725) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082P02AtanValue.hi = N3.frac (1503014422727) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((690026784481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-409484843295 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-409484843295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235941254828806229 : Int) * (-409484843295 : Int) * (28285535309191769590071296000 : Int) = (-19322873552079876146796976911 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (-19322873552079876146796976911) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1503014422725 : Int) * (1767845956824485599379456 : Int) = (916179730734805158515625 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.lo) = N3.frac (916179730734805158515625) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19322873552079876146796976911 : Int) * 1767845956824485599379456 + (916179730734805158515625 : Int) * 28285535309191769590071296000) * (28285535309191769590071296000 : Int) = (-4663997860322993610546976911 : Int) * 28285535309191769590071296000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.lo)) = N3.frac (-4663997860322993610546976911) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((345013392241 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-204742421647 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-204742421647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (235941254828806229 : Int) * (-204742421647 : Int) * (70713838272979423975178240000 : Int) = (-48307183880081719739578039163 : Int) * 128627722502605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (-48307183880081719739578039163) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1503014422727 : Int) * (1767845956824485599379456 : Int) = (916179730736024281521875 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.hi) = N3.frac (916179730736024281521875) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48307183880081719739578039163 : Int) * 1767845956824485599379456 + (916179730736024281521875 : Int) * 70713838272979423975178240000) * (70713838272979423975178240000 : Int) = (-11659994650640748478703039163 : Int) * 70713838272979423975178240000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.hi)) = N3.frac (-11659994650640748478703039163) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28285535309191769590071296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-181298314609 : Int) * 28285535309191769590071296000 ≤ (-4663997860322993610546976911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22311742800430799818864984064 rfl
  have hInt80 : (-4663997860322993610546976911 : Int) * 1099511627776 < ((-181298314609 : Int)+1) * 28285535309191769590071296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5973792508760969771206311935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.lo))) = N3.frac (-181298314609) 1099511627776 := root129_rdn_cert (-181298314609 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70713838272979423975178240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-181298314605 : Int)-1) * 70713838272979423975178240000 < (-11659994650640748478703039163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26965515602749431016966848511 rfl
  have hInt84 : (-11659994650640748478703039163 : Int) * 1099511627776 ≤ (-181298314605 : Int) * 70713838272979423975178240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43748322670229992958211391488 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.hi))) = N3.frac (-181298314605) 1099511627776 := root129_rup_cert (-181298314605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P02.g.lo = N3.frac (-181298314609) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-181298314609 : Int) * 1099511627776 = (-181298314609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.lo))) = q11EdgeS003G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P02.g.hi = N3.frac (-181298314605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-181298314605 : Int) * 1099511627776 = (-181298314605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P02AtanValue.hi))) = q11EdgeS003G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P02.l.lo = N3.frac (690026784481) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (690026784481 : Int) * 1099511627776 = (690026784481 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.lo) = q11EdgeS003G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P02.l.hi = N3.frac (345013392241) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (345013392241 : Int) * 549755813888 = (345013392241 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P02LogValue.hi) = q11EdgeS003G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P02.a.lo = N3.frac (1503014422725) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1503014422725 : Int) * 1099511627776 = (1503014422725 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082P02AtanValue.lo = q11EdgeS003G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P02.a.hi = N3.frac (1503014422727) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1503014422727 : Int) * 1099511627776 = (1503014422727 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082P02AtanValue.hi = q11EdgeS003G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P02_exact : edge (q11EdgeS003G027082X - pinnedEdge 2) q11EdgeS003G027082Y = q11EdgeS003G027082P02 := by
  rw [q11EdgeS003G027082P02U_exact]
  exact q11EdgeS003G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
