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
def q11EdgeS003G027082F00U : Rat := ((364568977331411229 : Rat) / 128627722502605000)
def q11EdgeS003G027082F00LogArgument : Rat := ((135288556679459894618018868707290441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082F00AtanArgument : Rat := ((364568977331411229 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082F00U_exact : q11EdgeS003G027082X + frequencyEdge 0 = q11EdgeS003G027082F00U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 2 + (1 : Int) * 128627722502605000) * (128627722502605000 : Int) = (364568977331411229 : Int) * 128627722502605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G027082X + frequencyEdge 0) = N3.frac (364568977331411229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082F00U = N3.frac (364568977331411229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (364568977331411229 : Int) * 128627722502605000 = (364568977331411229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X + frequencyEdge 0) = q11EdgeS003G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082F00LogArgument_exact : q11EdgeS003G027082F00U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082F00LogArgument := by
  have hBridge1 : q11EdgeS003G027082F00U = N3.frac (364568977331411229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364568977331411229 : Int) * (364568977331411229 : Int) * (16545090996207156684231786025000000 : Int) = (132910539232471034555518868707290441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082F00U * q11EdgeS003G027082F00U) = N3.frac (132910539232471034555518868707290441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00U ^ 2) = (q11EdgeS003G027082F00U * q11EdgeS003G027082F00U) := pow_two q11EdgeS003G027082F00U
  have hBridge8 : (q11EdgeS003G027082F00U ^ 2) = N3.frac (132910539232471034555518868707290441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((132910539232471034555518868707290441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082F00U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082F00LogArgument = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 = (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082F00U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082F00AtanArgument_exact : q11EdgeS003G027082F00U / q11EdgeS003G027082Y = q11EdgeS003G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G027082F00U = N3.frac (364568977331411229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364568977331411229 : Int) * 25725544500521 * (48764920250000000 : Int) = (364568977331411229 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082F00U / q11EdgeS003G027082Y) = N3.frac (364568977331411229) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082F00AtanArgument = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364568977331411229 : Int) * 48764920250000000 = (364568977331411229 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082F00U / q11EdgeS003G027082Y) = q11EdgeS003G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082F00LogK : Int := 3
def q11EdgeS003G027082F00LogDown : Rat := ((561916451563 : Rat) / 549755813888)
def q11EdgeS003G027082F00LogUp : Rat := ((1123832903127 : Rat) / 1099511627776)
def q11EdgeS003G027082F00LogY : Rat := ((12160637675 : Rat) / 1111672265451)
theorem q11EdgeS003G027082F00LogK_exact : logRed q11EdgeS003G027082F00LogArgument = q11EdgeS003G027082F00LogK := by
  have hBridge1 : q11EdgeS003G027082F00LogArgument = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4961380947479389121459010905479161 : Int) * 135288556679459894618018868707290441 + (-40569016373214852207034081662712364 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082F00LogArgument.num = (135288556679459894618018868707290441 : Int) ∧ q11EdgeS003G027082F00LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (4961380947479389121459010905479161) (-40569016373214852207034081662712364) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 135288556679459894618018868707290441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (135288556679459894618018868707290441 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 135288556679459894618018868707290441 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132360727969657253473854288200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135288556679459894618018868707290441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082F00LogArgument / pow2z (3 : Int)) = N3.frac (135288556679459894618018868707290441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (132360727969657253473854288200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132360727969657253473854288199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (135288556679459894618018868707290441 : Int) * 3 ≤ (4 : Int) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123577241840249330041360546678128677 rfl
  have hBridge42 : (q11EdgeS003G027082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (132360727969657253473854288200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132360727969657253473854288199999999 rfl
  have hInt45 : (2 : Int) * 132360727969657253473854288200000000 ≤ (135288556679459894618018868707290441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141144214099065176906348029721871323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 113 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 135288556679459894618018868707290441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G027082F00LogDown_exact : rdn (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK) = q11EdgeS003G027082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogArgument = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132360727969657253473854288200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135288556679459894618018868707290441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK) = N3.frac (135288556679459894618018868707290441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132360727969657253473854288200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123832903126 : Int) * 132360727969657253473854288200000000 ≤ (135288556679459894618018868707290441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87927385262034828124656749114889216 rfl
  have hInt18 : (135288556679459894618018868707290441 : Int) * 1099511627776 < ((1123832903126 : Int)+1) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44433342707622425349197539085110783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK)) = N3.frac (1123832903126) 1099511627776 := root129_rdn_cert (1123832903126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F00LogDown = N3.frac (561916451563) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123832903126 : Int) * 549755813888 = (561916451563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK)) = q11EdgeS003G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F00LogUp_exact : rup (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK) = q11EdgeS003G027082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogArgument = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132360727969657253473854288200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135288556679459894618018868707290441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (135288556679459894618018868707290441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK) = N3.frac (135288556679459894618018868707290441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132360727969657253473854288200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123832903127 : Int)-1) * 132360727969657253473854288200000000 < (135288556679459894618018868707290441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87927385262034828124656749114889215 rfl
  have hInt18 : (135288556679459894618018868707290441 : Int) * 1099511627776 ≤ (1123832903127 : Int) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44433342707622425349197539085110784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK)) = N3.frac (1123832903127) 1099511627776 := root129_rup_cert (1123832903127 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F00LogUp = N3.frac (1123832903127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123832903127 : Int) * 1099511627776 = (1123832903127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082F00LogArgument / pow2z q11EdgeS003G027082F00LogK)) = q11EdgeS003G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F00LogY_exact : logCoordinate q11EdgeS003G027082F00LogDown = q11EdgeS003G027082F00LogY := by
  have hBridge1 : q11EdgeS003G027082F00LogDown = N3.frac (561916451563) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((561916451563 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12160637675 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082F00LogDown - (1 : Rat)) = N3.frac (12160637675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((561916451563 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111672265451 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082F00LogDown + (1 : Rat)) = N3.frac (1111672265451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12160637675 : Int) * 549755813888 * (1111672265451 : Int) = (12160637675 : Int) * 549755813888 * (1111672265451 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082F00LogDown - (1 : Rat)) / (q11EdgeS003G027082F00LogDown + (1 : Rat))) = N3.frac (12160637675) (1111672265451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082F00LogDown = ((q11EdgeS003G027082F00LogDown - (1 : Rat)) / (q11EdgeS003G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082F00LogDown = N3.frac (12160637675) (1111672265451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt23 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12160637675 : Int) * 1111672265451 = (12160637675 : Int) * 1111672265451 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082F00LogDown = q11EdgeS003G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082F00LogH0 : Rat := ((73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484 : Rat) / 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359)
def q11EdgeS003G027082F00LogH1 : Rat := ((19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253 : Rat) / 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759)
def q11EdgeS003G027082F00LogH2 : Rat := ((48447036647639477976923127486986671756923395158465386860348075291082090784 : Rat) / 242214478409463353515897033532779380421269795237545474039406620496607125795)
def q11EdgeS003G027082F00LogH3 : Rat := ((5600398569169944098552301748516425798568771467437 : Rat) / 39199141321141562229616830470032534730109695354559)
def q11EdgeS003G027082F00LogH4 : Rat := ((503529570869648457600668 : Rat) / 4531322494500848230189137)
def q11EdgeS003G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F00LogP1 : Rat := ((147881108662629405625 : Rat) / 1235815225772958608233401)
def q11EdgeS003G027082F00LogP2 : Rat := ((21868822299288405833490594198940781640625 : Rat) / 1527239272252268658296759628702566288186092026801)
def q11EdgeS003G027082F00LogP3 : Rat := ((3233985686764801788106474795617390368473885955600256103515625 : Rat) / 1887385546047766391032963897658021146139764638214640057449921718155380201)
def q11EdgeS003G027082F00LogP4 : Rat := ((478245388757853837246284752773903819792441258955255466765086162282837066650390625 : Rat) / 2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601)
def q11EdgeS003G027082F00LogP5 : Rat := ((70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625 : Rat) / 2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001)
def q11EdgeS003G027082F00LogP6 : Rat := ((10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625 : Rat) / 3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401)
theorem q11EdgeS003G027082F00LogH6_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 6 0 = q11EdgeS003G027082F00LogH6 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082F00LogH5_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 5 1 = q11EdgeS003G027082F00LogH5 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1235815225772958608233401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH6)) = q11EdgeS003G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 5 0 q11EdgeS003G027082F00LogH6 q11EdgeS003G027082F00LogH5 q11EdgeS003G027082F00LogH6_exact hBridge32
theorem q11EdgeS003G027082F00LogH4_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 4 2 = q11EdgeS003G027082F00LogH4 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH4 = N3.frac (503529570869648457600668) (4531322494500848230189137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13593967483502544690567411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (1 : Int) * (13593967483502544690567411 : Int) = (147881108662629405625 : Int) * 1235815225772958608233401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH5) = N3.frac (147881108662629405625) (13593967483502544690567411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13593967483502544690567411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4531322494500848230189137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13593967483502544690567411 + (147881108662629405625 : Int) * 9) * (4531322494500848230189137 : Int) = (503529570869648457600668 : Int) * 9 * 13593967483502544690567411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH5)) = N3.frac (503529570869648457600668) (4531322494500848230189137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4531322494500848230189137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4531322494500848230189137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503529570869648457600668 : Int) * 4531322494500848230189137 = (503529570869648457600668 : Int) * 4531322494500848230189137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH5)) = q11EdgeS003G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 4 1 q11EdgeS003G027082F00LogH5 q11EdgeS003G027082F00LogH4 q11EdgeS003G027082F00LogH5_exact hBridge32
theorem q11EdgeS003G027082F00LogH3_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 3 3 = q11EdgeS003G027082F00LogH3 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH3 = N3.frac (5600398569169944098552301748516425798568771467437) (39199141321141562229616830470032534730109695354559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH4 = N3.frac (503529570869648457600668) (4531322494500848230189137) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4531322494500848230189137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5599877331591651747088118638576076390015670764937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (503529570869648457600668 : Int) * (5599877331591651747088118638576076390015670764937 : Int) = (74462511184621637740444277192772650442957500 : Int) * 1235815225772958608233401 * 4531322494500848230189137 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH4) = N3.frac (74462511184621637740444277192772650442957500) (5599877331591651747088118638576076390015670764937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5599877331591651747088118638576076390015670764937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39199141321141562229616830470032534730109695354559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5599877331591651747088118638576076390015670764937 + (74462511184621637740444277192772650442957500 : Int) * 7) * (39199141321141562229616830470032534730109695354559 : Int) = (5600398569169944098552301748516425798568771467437 : Int) * 7 * 5599877331591651747088118638576076390015670764937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH4)) = N3.frac (5600398569169944098552301748516425798568771467437) (39199141321141562229616830470032534730109695354559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39199141321141562229616830470032534730109695354559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39199141321141562229616830470032534730109695354559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5600398569169944098552301748516425798568771467437 : Int) * 39199141321141562229616830470032534730109695354559 = (5600398569169944098552301748516425798568771467437 : Int) * 39199141321141562229616830470032534730109695354559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH4)) = q11EdgeS003G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 3 2 q11EdgeS003G027082F00LogH4 q11EdgeS003G027082F00LogH3 q11EdgeS003G027082F00LogH4_exact hBridge32
theorem q11EdgeS003G027082F00LogH2_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 2 4 = q11EdgeS003G027082F00LogH2 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH2 = N3.frac (48447036647639477976923127486986671756923395158465386860348075291082090784) (242214478409463353515897033532779380421269795237545474039406620496607125795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH3 = N3.frac (5600398569169944098552301748516425798568771467437) (39199141321141562229616830470032534730109695354559) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39199141321141562229616830470032534730109695354559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48442895681892670703179406706555876084253959047509094807881324099321425159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (5600398569169944098552301748516425798568771467437 : Int) * (48442895681892670703179406706555876084253959047509094807881324099321425159 : Int) = (828193149361454748744156086159134533887222191258410493350238352133125 : Int) * 1235815225772958608233401 * 39199141321141562229616830470032534730109695354559 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH3) = N3.frac (828193149361454748744156086159134533887222191258410493350238352133125) (48442895681892670703179406706555876084253959047509094807881324099321425159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48442895681892670703179406706555876084253959047509094807881324099321425159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242214478409463353515897033532779380421269795237545474039406620496607125795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48442895681892670703179406706555876084253959047509094807881324099321425159 + (828193149361454748744156086159134533887222191258410493350238352133125 : Int) * 5) * (242214478409463353515897033532779380421269795237545474039406620496607125795 : Int) = (48447036647639477976923127486986671756923395158465386860348075291082090784 : Int) * 5 * 48442895681892670703179406706555876084253959047509094807881324099321425159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH3)) = N3.frac (48447036647639477976923127486986671756923395158465386860348075291082090784) (242214478409463353515897033532779380421269795237545474039406620496607125795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242214478409463353515897033532779380421269795237545474039406620496607125795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242214478409463353515897033532779380421269795237545474039406620496607125795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48447036647639477976923127486986671756923395158465386860348075291082090784 : Int) * 242214478409463353515897033532779380421269795237545474039406620496607125795 = (48447036647639477976923127486986671756923395158465386860348075291082090784 : Int) * 242214478409463353515897033532779380421269795237545474039406620496607125795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH3)) = q11EdgeS003G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 2 3 q11EdgeS003G027082F00LogH3 q11EdgeS003G027082F00LogH2 q11EdgeS003G027082F00LogH3_exact hBridge32
theorem q11EdgeS003G027082F00LogH1_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 1 5 = q11EdgeS003G027082F00LogH1 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH1 = N3.frac (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253) (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH2 = N3.frac (48447036647639477976923127486986671756923395158465386860348075291082090784) (242214478409463353515897033532779380421269795237545474039406620496607125795) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242214478409463353515897033532779380421269795237545474039406620496607125795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (48447036647639477976923127486986671756923395158465386860348075291082090784 : Int) * (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) = (1432880298174392537177386074946938806732843315148564160213567324424154422967396670256842052000 : Int) * 1235815225772958608233401 * 242214478409463353515897033532779380421269795237545474039406620496607125795 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH2) = N3.frac (1432880298174392537177386074946938806732843315148564160213567324424154422967396670256842052000) (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 + (1432880298174392537177386074946938806732843315148564160213567324424154422967396670256842052000 : Int) * 3) * (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) = (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253 : Int) * 3 * 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH2)) = N3.frac (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253) (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253 : Int) * 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 = (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253 : Int) * 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH2)) = q11EdgeS003G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 1 4 q11EdgeS003G027082F00LogH2 q11EdgeS003G027082F00LogH1 q11EdgeS003G027082F00LogH2_exact hBridge32
theorem q11EdgeS003G027082F00LogH0_exact : hsum (q11EdgeS003G027082F00LogY ^ 2) 0 6 = q11EdgeS003G027082F00LogH0 := by
  have hBridge1 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt2 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge6 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge8 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F00LogH0 = N3.frac (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484) (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F00LogH1 = N3.frac (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253) (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759) := rfl
  have hInt19 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147881108662629405625 : Int) * (19956922235036198557861229573278355470504231681468654106607141700920582595240599808864436383897253 : Int) * (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) = (2951251785611032981550903540293839122769136167841973894692682833174946064850852586732459679462569219058785076460248125 : Int) * 1235815225772958608233401 * 59866468064214072495972156561610225595092496514460516627340784400788475322452897236582538625535759 := rfl
  have hBridge23 : ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH1) = N3.frac (2951251785611032981550903540293839122769136167841973894692682833174946064850852586732459679462569219058785076460248125) (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 + (2951251785611032981550903540293839122769136167841973894692682833174946064850852586732459679462569219058785076460248125 : Int) * 1) * (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) = (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484 : Int) * 1 * 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH1)) = N3.frac (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484) (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484 : Int) * 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 = (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484 : Int) * 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F00LogY ^ 2) * q11EdgeS003G027082F00LogH1)) = q11EdgeS003G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 0 5 q11EdgeS003G027082F00LogH1 q11EdgeS003G027082F00LogH0 q11EdgeS003G027082F00LogH1_exact hBridge32
theorem q11EdgeS003G027082F00LogP0_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F00LogP0 := by
  have hBridge1 : q11EdgeS003G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F00LogP1_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F00LogP1 := by
  have hBridge1 : q11EdgeS003G027082F00LogP1 = N3.frac (147881108662629405625) (1235815225772958608233401) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (147881108662629405625 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP0 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147881108662629405625 : Int) * 1235815225772958608233401 = (147881108662629405625 : Int) * 1235815225772958608233401 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP0 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 0 q11EdgeS003G027082F00LogP0 q11EdgeS003G027082F00LogP1 q11EdgeS003G027082F00LogP0_exact hBridge19
theorem q11EdgeS003G027082F00LogP2_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F00LogP2 := by
  have hBridge1 : q11EdgeS003G027082F00LogP2 = N3.frac (21868822299288405833490594198940781640625) (1527239272252268658296759628702566288186092026801) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP1 = N3.frac (147881108662629405625) (1235815225772958608233401) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1527239272252268658296759628702566288186092026801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147881108662629405625 : Int) * (147881108662629405625 : Int) * (1527239272252268658296759628702566288186092026801 : Int) = (21868822299288405833490594198940781640625 : Int) * 1235815225772958608233401 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP1 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (21868822299288405833490594198940781640625) (1527239272252268658296759628702566288186092026801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1527239272252268658296759628702566288186092026801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1527239272252268658296759628702566288186092026801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21868822299288405833490594198940781640625 : Int) * 1527239272252268658296759628702566288186092026801 = (21868822299288405833490594198940781640625 : Int) * 1527239272252268658296759628702566288186092026801 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP1 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 1 q11EdgeS003G027082F00LogP1 q11EdgeS003G027082F00LogP2 q11EdgeS003G027082F00LogP1_exact hBridge19
theorem q11EdgeS003G027082F00LogP3_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F00LogP3 := by
  have hBridge1 : q11EdgeS003G027082F00LogP3 = N3.frac (3233985686764801788106474795617390368473885955600256103515625) (1887385546047766391032963897658021146139764638214640057449921718155380201) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP2 = N3.frac (21868822299288405833490594198940781640625) (1527239272252268658296759628702566288186092026801) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (1527239272252268658296759628702566288186092026801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1887385546047766391032963897658021146139764638214640057449921718155380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21868822299288405833490594198940781640625 : Int) * (147881108662629405625 : Int) * (1887385546047766391032963897658021146139764638214640057449921718155380201 : Int) = (3233985686764801788106474795617390368473885955600256103515625 : Int) * 1527239272252268658296759628702566288186092026801 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP2 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (3233985686764801788106474795617390368473885955600256103515625) (1887385546047766391032963897658021146139764638214640057449921718155380201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1887385546047766391032963897658021146139764638214640057449921718155380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887385546047766391032963897658021146139764638214640057449921718155380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3233985686764801788106474795617390368473885955600256103515625 : Int) * 1887385546047766391032963897658021146139764638214640057449921718155380201 = (3233985686764801788106474795617390368473885955600256103515625 : Int) * 1887385546047766391032963897658021146139764638214640057449921718155380201 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP2 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 2 q11EdgeS003G027082F00LogP2 q11EdgeS003G027082F00LogP3 q11EdgeS003G027082F00LogP2_exact hBridge19
theorem q11EdgeS003G027082F00LogP4_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F00LogP4 := by
  have hBridge1 : q11EdgeS003G027082F00LogP4 = N3.frac (478245388757853837246284752773903819792441258955255466765086162282837066650390625) (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP3 = N3.frac (3233985686764801788106474795617390368473885955600256103515625) (1887385546047766391032963897658021146139764638214640057449921718155380201) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (1887385546047766391032963897658021146139764638214640057449921718155380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3233985686764801788106474795617390368473885955600256103515625 : Int) * (147881108662629405625 : Int) * (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 : Int) = (478245388757853837246284752773903819792441258955255466765086162282837066650390625 : Int) * 1887385546047766391032963897658021146139764638214640057449921718155380201 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP3 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (478245388757853837246284752773903819792441258955255466765086162282837066650390625) (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478245388757853837246284752773903819792441258955255466765086162282837066650390625 : Int) * 2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 = (478245388757853837246284752773903819792441258955255466765086162282837066650390625 : Int) * 2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP3 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 3 q11EdgeS003G027082F00LogP3 q11EdgeS003G027082F00LogP4 q11EdgeS003G027082F00LogP3_exact hBridge19
theorem q11EdgeS003G027082F00LogP5_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F00LogP5 := by
  have hBridge1 : q11EdgeS003G027082F00LogP5 = N3.frac (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625) (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP4 = N3.frac (478245388757853837246284752773903819792441258955255466765086162282837066650390625) (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478245388757853837246284752773903819792441258955255466765086162282837066650390625 : Int) * (147881108662629405625 : Int) * (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 : Int) = (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625 : Int) * 2332459794709639188154759346556242555652954409654305842623666924706044493082580411814904102293601 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP4 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625) (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625 : Int) * 2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 = (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625 : Int) * 2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP4 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 4 q11EdgeS003G027082F00LogP4 q11EdgeS003G027082F00LogP5 q11EdgeS003G027082F00LogP4_exact hBridge19
theorem q11EdgeS003G027082F00LogP6_exact : (q11EdgeS003G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F00LogP6 := by
  have hBridge1 : q11EdgeS003G027082F00LogP6 = N3.frac (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625) (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401) := rfl
  have hBridge2 : q11EdgeS003G027082F00LogP5 = N3.frac (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625) (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001) := rfl
  have hBridge3 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hInt4 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge8 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge10 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge9.trans hBridge8
  have hInt11 : (2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70723458302301626849546003348842122826410501519200563137525755806434740015118232871079349517822265625 : Int) * (147881108662629405625 : Int) * (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 : Int) = (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625 : Int) * 2882489327805441439657418176288633238312442701455121887426590748369039726029491499660120846423871915135586868646836767001 * 1235815225772958608233401 := rfl
  have hBridge15 : (q11EdgeS003G027082F00LogP5 * (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625) (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625 : Int) * 3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 = (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625 : Int) * 3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 := rfl
  have hBridge19 : (q11EdgeS003G027082F00LogP5 * (q11EdgeS003G027082F00LogY ^ 2)) = q11EdgeS003G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00LogY ^ 2) 5 q11EdgeS003G027082F00LogP5 q11EdgeS003G027082F00LogP6 q11EdgeS003G027082F00LogP5_exact hBridge19
def q11EdgeS003G027082F00LogPositive : QI := ⟨((577606584413 : Rat) / 274877906944), ((1155213168827 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082F00LogPositive_exact : logPos q11EdgeS003G027082F00LogArgument q11EdgeS003G027082F00LogK = q11EdgeS003G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082F00LogArgument q11EdgeS003G027082F00LogK q11EdgeS003G027082F00LogDown q11EdgeS003G027082F00LogUp q11EdgeS003G027082F00LogY q11EdgeS003G027082F00LogH0 q11EdgeS003G027082F00LogP6 q11EdgeS003G027082F00LogPositive
    q11EdgeS003G027082F00LogDown_exact q11EdgeS003G027082F00LogUp_exact q11EdgeS003G027082F00LogY_exact q11EdgeS003G027082F00LogH0_exact q11EdgeS003G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00LogDown = N3.frac (561916451563) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082F00LogUp = N3.frac (1123832903127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F00LogY = N3.frac (12160637675) (1111672265451) := rfl
  have hBridge7 : q11EdgeS003G027082F00LogH0 = N3.frac (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484) (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359) := rfl
  have hBridge8 : q11EdgeS003G027082F00LogP6 = N3.frac (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625) (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (561916451563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561916451562 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111672265451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111672265450 rfl
  have hInt15 : (0 : Int) * 1111672265451 ≤ (12160637675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12160637675 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12160637675 : Int) * (73986843998791941317521950761615213622475465140182637084510521890971861247488466010529834184558841724365788413678603934484 : Int) * (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) = (899727202586056936072246572071192910630648368146854132910750811441264658251080738895606048296249153927684572064458516347089362084700 : Int) * 1111672265451 * 73983892747006330284540399858074919783352696004014795110615829208138686301423615157943101724879379155146729628602143686359 := rfl
  have hBridge21 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0) = N3.frac (899727202586056936072246572071192910630648368146854132910750811441264658251080738895606048296249153927684572064458516347089362084700) (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (899727202586056936072246572071192910630648368146854132910750811441264658251080738895606048296249153927684572064458516347089362084700 : Int) * (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) = (1799454405172113872144493144142385821261296736293708265821501622882529316502161477791212096592498307855369144128917032694178724169400 : Int) * 1 * 82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) = N3.frac (1799454405172113872144493144142385821261296736293708265821501622882529316502161477791212096592498307855369144128917032694178724169400) (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3960025845824751057142072171713452694774645283961321961259246898123142751384720969064389220218845245900167285236350755698381523674714768814527898953701245851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12160637675 : Int) * (10458663422199606667312010840983693140779192007922698224927293824176979586274365354546433524078469010901510715484619140625 : Int) * (3960025845824751057142072171713452694774645283961321961259246898123142751384720969064389220218845245900167285236350755698381523674714768814527898953701245851 : Int) = (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 1111672265451 * 3562224199430025308042681768071458738223011611270830548764389944216520402749339318476599024970636544250215870753511510866512291978353642862800401 := rfl
  have hBridge31 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) = N3.frac (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875) (3960025845824751057142072171713452694774645283961321961259246898123142751384720969064389220218845245900167285236350755698381523674714768814527898953701245851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111672265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12160637675 : Int) * (12160637675 : Int) * (1235815225772958608233401 : Int) = (147881108662629405625 : Int) * 1111672265451 * 1111672265451 := rfl
  have hBridge36 : (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) = N3.frac (147881108662629405625) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082F00LogY ^ 2) = (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogY) := pow_two q11EdgeS003G027082F00LogY
  have hBridge38 : (q11EdgeS003G027082F00LogY ^ 2) = N3.frac (147881108662629405625) (1235815225772958608233401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1235815225772958608233401 - (147881108662629405625 : Int) * 1) * (1235815225772958608233401 : Int) = (1235667344664295978827776 : Int) * 1 * 1235815225772958608233401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2)) = N3.frac (1235667344664295978827776) (1235815225772958608233401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3960025845824751057142072171713452694774645283961321961259246898123142751384720969064389220218845245900167285236350755698381523674714768814527898953701245851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1235815225772958608233401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3959551978048889216019248969968460368185925922124140037705782746086651758288380960546668018617350126410303551441865836449703194500057771538714370967890558976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1235667344664295978827776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 1235815225772958608233401 * (3959551978048889216019248969968460368185925922124140037705782746086651758288380960546668018617350126410303551441865836449703194500057771538714370967890558976 : Int) = (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 3960025845824751057142072171713452694774645283961321961259246898123142751384720969064389220218845245900167285236350755698381523674714768814527898953701245851 * (1235667344664295978827776 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))) = N3.frac (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875) (3959551978048889216019248969968460368185925922124140037705782746086651758288380960546668018617350126410303551441865836449703194500057771538714370967890558976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3959551978048889216019248969968460368185925922124140037705782746086651758288380960546668018617350126410303551441865836449703194500057771538714370967890558976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * (1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 : Int) = (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 1 * 3959551978048889216019248969968460368185925922124140037705782746086651758288380960546668018617350126410303551441865836449703194500057771538714370967890558976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2)))) = N3.frac (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875) (1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G027082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G027082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G027082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1123832903127 : Int) * 549755813888 - (561916451563 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123832903126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561916451563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1123832903126 : Int) = (1 : Int) * 1099511627776 * (561916451563 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) / q11EdgeS003G027082F00LogDown) = N3.frac (1) (1123832903126) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1799454405172113872144493144142385821261296736293708265821501622882529316502161477791212096592498307855369144128917032694178724169400 : Int) * 1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 - (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909) * (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) = (3335290570025244205047146567382697667905217508544932165600562758281544062479522172087645400887788869360434537390529432271464310735847512650104300068524272225 : Int) * 82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 * 1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) = N3.frac (3335290570025244205047146567382697667905217508544932165600562758281544062479522172087645400887788869360434537390529432271464310735847512650104300068524272225) (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3335290570025244205047146567382697667905217508544932165600562758281544062479522172087645400887788869360434537390529432271464310735847512650104300068524272225 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) * (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Int) = (152745761894917081586079906487419855761489300707403198017799696351860237393595230550176104527870160725326903666171129018686240082507746499342616052608443661888026819931929813 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogK : Rat) * L2.lo)) = N3.frac (152745761894917081586079906487419855761489300707403198017799696351860237393595230550176104527870160725326903666171129018686240082507746499342616052608443661888026819931929813) (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1799454405172113872144493144142385821261296736293708265821501622882529316502161477791212096592498307855369144128917032694178724169400 : Int) * 1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 + (127184016442144968208695630012874732868398521187603662521706473414081403824553960217212092049791649910288896921138465404510498046875 : Int) * 82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909) * (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) = (3335290570025244205047166153721229758230321647671954148309424491653806953443550514884551169423977850670307988052705100185550495225973367973776594685223490975 : Int) * 82245841656948334785652975752559544951244789682931642271939896995552428807698610509060991071854405155116351332541928918169725935682909 * 1979775989024444608009624484984230184092962961062070018852891373043325879144190480273334009308675063205151775720932918224851597250028885769357185483945279488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) = N3.frac (3335290570025244205047166153721229758230321647671954148309424491653806953443550514884551169423977850670307988052705100185550495225973367973776594685223490975) (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123832903126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3335290570025244205047166153721229758230321647671954148309424491653806953443550514884551169423977850670307988052705100185550495225973367973776594685223490975 : Int) * 1123832903126 + (1 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) * (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) = (3335290570160889593904223772562588619361454153473517650202002903031043303935776949130605750605824456106325648039172378028026119642854891073056374620382811551 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 * 1123832903126 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) / q11EdgeS003G027082F00LogDown)) = N3.frac (3335290570160889593904223772562588619361454153473517650202002903031043303935776949130605750605824456106325648039172378028026119642854891073056374620382811551) (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3335290570160889593904223772562588619361454153473517650202002903031043303935776949130605750605824456106325648039172378028026119642854891073056374620382811551 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576) * (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Int) = (152745761894981762348043944124484092238342890671773898213649551101899737351543568431367343230549004980626009914454013084961336913399614557801370016802081134011516919765795627 : Int) * 152442751154882234816741085343785724175158148001779391451672635724336092694102666981046718716767979866796686730511834703313572988252224204240503282263786520576 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) / q11EdgeS003G027082F00LogDown)) + ((q11EdgeS003G027082F00LogK : Rat) * L2.hi)) = N3.frac (152745761894981762348043944124484092238342890671773898213649551101899737351543568431367343230549004980626009914454013084961336913399614557801370016802081134011516919765795627) (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2310426337652 : Int) * 72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 ≤ (152745761894917081586079906487419855761489300707403198017799696351860237393595230550176104527870160725326903666171129018686240082507746499342616052608443661888026819931929813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21093136558835400135154818274681224703262041344732728442276527660237125709906113990248219900865138465431234694537114553849676350929591224212436635509966228100990208613285888 rfl
  have hInt114 : (152745761894917081586079906487419855761489300707403198017799696351860237393595230550176104527870160725326903666171129018686240082507746499342616052608443661888026819931929813 : Int) * 1099511627776 < ((2310426337652 : Int)+1) * 72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51597231690524796367884105629635545933848739372058134333369985193545572298680133921704141547789026738996811880299537583579357399724736265755149539580721771899009791386714111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogK : Rat) * L2.lo))) = N3.frac (2310426337652) 1099511627776 := root129_rdn_cert (2310426337652 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2310426337654 : Int)-1) * 72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 < (152745761894981762348043944124484092238342890671773898213649551101899737351543568431367343230549004980626009914454013084961336913399614557801370016802081134011516919765795627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19520018182346212733943252910250502620637676447697661575726213867314960763541626010482397354517798068489452749726043962357493397680560661484006697347701182655538530512535551 rfl
  have hInt118 : (152745761894981762348043944124484092238342890671773898213649551101899737351543568431367343230549004980626009914454013084961336913399614557801370016802081134011516919765795627 : Int) * 1099511627776 ≤ (2310426337654 : Int) * 72690368249360196503038923904316770637110780716790862775646512853782698008586247911952361448654165204428046574836652137429033750654327489967586175090688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53170350067013983769095670994066268016473104269093201199920298986467737245044621901469964094136367135938593825110608175071540352973766828483579477742986817344461469487464448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) / q11EdgeS003G027082F00LogDown)) + ((q11EdgeS003G027082F00LogK : Rat) * L2.hi))) = N3.frac (2310426337654) 1099511627776 := root129_rup_cert (2310426337654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082F00LogPositive.lo = N3.frac (577606584413) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G027082F00LogPositive.hi = N3.frac (1155213168827) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2310426337652 : Int) * 274877906944 = (577606584413 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogK : Rat) * L2.lo))) = q11EdgeS003G027082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2310426337654 : Int) * 549755813888 = (1155213168827 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082F00LogY * q11EdgeS003G027082F00LogP6) / ((1 : Rat) - (q11EdgeS003G027082F00LogY ^ 2))))) + ((q11EdgeS003G027082F00LogUp - q11EdgeS003G027082F00LogDown) / q11EdgeS003G027082F00LogDown)) + ((q11EdgeS003G027082F00LogK : Rat) * L2.hi))) = q11EdgeS003G027082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082F00LogValue : QI := ⟨((577606584413 : Rat) / 274877906944), ((1155213168827 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082F00LogValue_exact : logI q11EdgeS003G027082F00LogArgument = q11EdgeS003G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082F00LogArgument q11EdgeS003G027082F00LogK q11EdgeS003G027082F00LogPositive q11EdgeS003G027082F00LogValue q11EdgeS003G027082F00LogK_exact q11EdgeS003G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00LogArgument = N3.frac (135288556679459894618018868707290441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (135288556679459894618018868707290441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135288556679459894618018868707290440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F00LogPositive.lo = N3.frac (577606584413) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G027082F00LogPositive.hi = N3.frac (1155213168827) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G027082F00LogValue.lo = N3.frac (577606584413) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G027082F00LogValue.hi = N3.frac (1155213168827) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (577606584413 : Int) * 274877906944 = (577606584413 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G027082F00LogPositive.lo = q11EdgeS003G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1155213168827 : Int) * 549755813888 = (1155213168827 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G027082F00LogPositive.hi = q11EdgeS003G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082F00AtanMagnitude : Rat := ((364568977331411229 : Rat) / 48764920250000000)
def q11EdgeS003G027082F00AtanReduced : Rat := ((48764920250000000 : Rat) / 364568977331411229)
def q11EdgeS003G027082F00AtanRatio : Rat := ((-169509296331411229 : Rat) / 1507040829575644916)
def q11EdgeS003G027082F00AtanDown : Rat := ((-123671129989 : Rat) / 1099511627776)
def q11EdgeS003G027082F00AtanUp : Rat := ((-30917782497 : Rat) / 274877906944)
def q11EdgeS003G027082F00AtanIndex : Nat := 1
theorem q11EdgeS003G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082F00AtanArgument = q11EdgeS003G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082F00AtanArgument = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (364568977331411229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364568977331411229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082F00AtanMagnitude = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (364568977331411229 : Int) * 48764920250000000 = (364568977331411229 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082F00AtanArgument = q11EdgeS003G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082F00AtanMagnitude = q11EdgeS003G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G027082F00AtanMagnitude = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (364568977331411229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315804057081411228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (364568977331411229 : Int) = (48764920250000000 : Int) * 1 * (364568977331411229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082F00AtanMagnitude) = N3.frac (48764920250000000) (364568977331411229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082F00AtanReduced = N3.frac (48764920250000000) (364568977331411229) := rfl
  have hInt14 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 364568977331411229 = (48764920250000000 : Int) * 364568977331411229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082F00AtanMagnitude) = q11EdgeS003G027082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082F00AtanIndex_exact : atIdx q11EdgeS003G027082F00AtanReduced = q11EdgeS003G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G027082F00AtanReduced = N3.frac (48764920250000000) (364568977331411229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (364568977331411229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364568977331411228 rfl
  have hInt12 : (1 : Int) * 364568977331411229 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25550384668588771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (364568977331411229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364568977331411228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 364568977331411229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703587569994233686 rfl
  have hBridge25 : q11EdgeS003G027082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082F00AtanIndex]
theorem q11EdgeS003G027082F00AtanRatio_exact : (q11EdgeS003G027082F00AtanReduced - (q11EdgeS003G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082F00AtanReduced * ((q11EdgeS003G027082F00AtanIndex : Rat) / 4)) = q11EdgeS003G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G027082F00AtanReduced = N3.frac (48764920250000000) (364568977331411229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1458275909325644916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 364568977331411229) * (1458275909325644916 : Int) = (-169509296331411229 : Int) * 364568977331411229 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082F00AtanReduced - ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-169509296331411229) (1458275909325644916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (364568977331411229 : Int) = (12191230062500000 : Int) * 364568977331411229 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082F00AtanReduced * ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (364568977331411229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 364568977331411229 + (12191230062500000 : Int) * 1) * (364568977331411229 : Int) = (376760207393911229 : Int) * 1 * 364568977331411229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082F00AtanReduced * ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (376760207393911229) (364568977331411229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1458275909325644916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (364568977331411229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1507040829575644916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (376760207393911229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-169509296331411229 : Int) * 364568977331411229 * (1507040829575644916 : Int) = (-169509296331411229 : Int) * 1458275909325644916 * (376760207393911229 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F00AtanReduced - ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F00AtanReduced * ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-169509296331411229) (1507040829575644916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082F00AtanRatio = N3.frac (-169509296331411229) (1507040829575644916) := rfl
  have hInt35 : (1507040829575644916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1507040829575644916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-169509296331411229 : Int) * 1507040829575644916 = (-169509296331411229 : Int) * 1507040829575644916 := rfl
  have hBridge38 : ((q11EdgeS003G027082F00AtanReduced - ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F00AtanReduced * ((q11EdgeS003G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082F00AtanDown_exact : rdn q11EdgeS003G027082F00AtanRatio = q11EdgeS003G027082F00AtanDown := by
  have hBridge1 : q11EdgeS003G027082F00AtanRatio = N3.frac (-169509296331411229) (1507040829575644916) := rfl
  have hInt2 : 0 < (1507040829575644916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123671129989 : Int) * 1507040829575644916 ≤ (-169509296331411229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665672558108289220 rfl
  have hInt4 : (-169509296331411229 : Int) * 1099511627776 < ((-123671129989 : Int)+1) * 1507040829575644916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841368271467355695 rfl
  have hBridge5 : (rdn q11EdgeS003G027082F00AtanRatio) = N3.frac (-123671129989) 1099511627776 := root129_rdn_cert (-123671129989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123671129989 : Int) * 1099511627776 = (-123671129989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082F00AtanRatio) = q11EdgeS003G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082F00AtanUp_exact : rup q11EdgeS003G027082F00AtanRatio = q11EdgeS003G027082F00AtanUp := by
  have hBridge1 : q11EdgeS003G027082F00AtanRatio = N3.frac (-169509296331411229) (1507040829575644916) := rfl
  have hInt2 : 0 < (1507040829575644916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123671129988 : Int)-1) * 1507040829575644916 < (-169509296331411229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665672558108289219 rfl
  have hInt4 : (-169509296331411229 : Int) * 1099511627776 ≤ (-123671129988 : Int) * 1507040829575644916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 841368271467355696 rfl
  have hBridge5 : (rup q11EdgeS003G027082F00AtanRatio) = N3.frac (-123671129988) 1099511627776 := root129_rup_cert (-123671129988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F00AtanUp = N3.frac (-30917782497) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123671129988 : Int) * 274877906944 = (-30917782497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082F00AtanRatio) = q11EdgeS003G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082F00AtanH0 : Rat := ((810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G027082F00AtanH1 : Rat := ((222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G027082F00AtanH2 : Rat := ((110315275142286816007260017284506130658529871417760026971851707995582809063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G027082F00AtanH3 : Rat := ((13025424656842680445161050162225155448022148399565 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G027082F00AtanH4 : Rat := ((1196412098202374155046077 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F00AtanP1 : Rat := ((15294548392756135140121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082F00AtanP2 : Rat := ((233923210538359276647516410820989804303894641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082F00AtanP3 : Rat := ((3577749863767817888545531747409091035687302587169205015238555991561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082F00AtanP4 : Rat := ((54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082F00AtanP5 : Rat := ((836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082F00AtanP6 : Rat := ((12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082F00AtanH6_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 6 0 = q11EdgeS003G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082F00AtanH5_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 5 1 = q11EdgeS003G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15294548392756135140121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH6)) = q11EdgeS003G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 5 0 q11EdgeS003G027082F00AtanH6 q11EdgeS003G027082F00AtanH5 q11EdgeS003G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_205b8a79a21e6244 : q11EdgeS003G027082F00AtanH4 = N3.frac (1196412098202374155046077) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanH4_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 4 2 = q11EdgeS003G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH4 = N3.frac (1196412098202374155046077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_205b8a79a21e6244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15294548392756135140121 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1390413490250557740011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH5) = N3.frac (-1390413490250557740011) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1390413490250557740011 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196412098202374155046077 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH5)) = N3.frac (1196412098202374155046077) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196412098202374155046077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196412098202374155046077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH5)) = q11EdgeS003G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 4 1 q11EdgeS003G027082F00AtanH5 q11EdgeS003G027082F00AtanH4 q11EdgeS003G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a87a9e3530075bf9 : q11EdgeS003G027082F00AtanH3 = N3.frac (13025424656842680445161050162225155448022148399565) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanH3_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 3 3 = q11EdgeS003G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH3 = N3.frac (13025424656842680445161050162225155448022148399565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a87a9e3530075bf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH4 = N3.frac (1196412098202374155046077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_205b8a79a21e6244
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15294548392756135140121 : Int) * (1196412098202374155046077 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-18298582733635116953159047460198818411606355317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH4) = N3.frac (-18298582733635116953159047460198818411606355317) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-18298582733635116953159047460198818411606355317 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13025424656842680445161050162225155448022148399565 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH4)) = N3.frac (13025424656842680445161050162225155448022148399565) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13025424656842680445161050162225155448022148399565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13025424656842680445161050162225155448022148399565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH4)) = q11EdgeS003G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 3 2 q11EdgeS003G027082F00AtanH4 q11EdgeS003G027082F00AtanH3 q11EdgeS003G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_543158c7ab911634 : q11EdgeS003G027082F00AtanH2 = N3.frac (110315275142286816007260017284506130658529871417760026971851707995582809063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanH2_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 2 4 = q11EdgeS003G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH2 = N3.frac (110315275142286816007260017284506130658529871417760026971851707995582809063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_543158c7ab911634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH3 = N3.frac (13025424656842680445161050162225155448022148399565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a87a9e3530075bf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15294548392756135140121 : Int) * (13025424656842680445161050162225155448022148399565 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-199217987750279351297545052459547167720322817080793477961896537170447365 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH3) = N3.frac (-199217987750279351297545052459547167720322817080793477961896537170447365) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-199217987750279351297545052459547167720322817080793477961896537170447365 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110315275142286816007260017284506130658529871417760026971851707995582809063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH3)) = N3.frac (110315275142286816007260017284506130658529871417760026971851707995582809063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110315275142286816007260017284506130658529871417760026971851707995582809063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110315275142286816007260017284506130658529871417760026971851707995582809063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH3)) = q11EdgeS003G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 2 3 q11EdgeS003G027082F00AtanH3 q11EdgeS003G027082F00AtanH2 q11EdgeS003G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0af1b66007dd48e7 : q11EdgeS003G027082F00AtanH1 = N3.frac (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanH1_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 1 5 = q11EdgeS003G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH1 = N3.frac (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0af1b66007dd48e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH2 = N3.frac (110315275142286816007260017284506130658529871417760026971851707995582809063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_543158c7ab911634
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15294548392756135140121 : Int) * (110315275142286816007260017284506130658529871417760026971851707995582809063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1687222314123913648993838267518655946100260871004239399092543260708608426005422860075910293716623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH2) = N3.frac (-1687222314123913648993838267518655946100260871004239399092543260708608426005422860075910293716623) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1687222314123913648993838267518655946100260871004239399092543260708608426005422860075910293716623 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH2)) = N3.frac (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH2)) = q11EdgeS003G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 1 4 q11EdgeS003G027082F00AtanH2 q11EdgeS003G027082F00AtanH1 q11EdgeS003G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a84bc710469c9953 : q11EdgeS003G027082F00AtanH0 = N3.frac (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanH0_exact : hsum (-q11EdgeS003G027082F00AtanDown ^ 2) 0 6 = q11EdgeS003G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge8 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (-15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F00AtanH0 = N3.frac (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a84bc710469c9953
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F00AtanH1 = N3.frac (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0af1b66007dd48e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15294548392756135140121 : Int) * (222591416457571645002483440880284316087183713976444301445346825560624462780961834892335108834623857 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3404435190822463931170405747967528837077051405337915428568340464727282660511149002611076358309210380471744039129024466697 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH1) = N3.frac (-3404435190822463931170405747967528837077051405337915428568340464727282660511149002611076358309210380471744039129024466697) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3404435190822463931170405747967528837077051405337915428568340464727282660511149002611076358309210380471744039129024466697 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH1)) = N3.frac (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F00AtanDown ^ 2)) * q11EdgeS003G027082F00AtanH1)) = q11EdgeS003G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F00AtanDown ^ 2) 0 5 q11EdgeS003G027082F00AtanH1 q11EdgeS003G027082F00AtanH0 q11EdgeS003G027082F00AtanH1_exact hBridge33
theorem q11EdgeS003G027082F00AtanP0_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67cc27e20954b7a4 : q11EdgeS003G027082F00AtanP1 = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP1_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP1 = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67cc27e20954b7a4
  have hBridge2 : q11EdgeS003G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP0 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15294548392756135140121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15294548392756135140121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP0 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 0 q11EdgeS003G027082F00AtanP0 q11EdgeS003G027082F00AtanP1 q11EdgeS003G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f906731e9db125ca : q11EdgeS003G027082F00AtanP2 = N3.frac (233923210538359276647516410820989804303894641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP2_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP2 = N3.frac (233923210538359276647516410820989804303894641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f906731e9db125ca
  have hBridge2 : q11EdgeS003G027082F00AtanP1 = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67cc27e20954b7a4
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15294548392756135140121 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (233923210538359276647516410820989804303894641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP1 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (233923210538359276647516410820989804303894641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233923210538359276647516410820989804303894641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (233923210538359276647516410820989804303894641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP1 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 1 q11EdgeS003G027082F00AtanP1 q11EdgeS003G027082F00AtanP2 q11EdgeS003G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c139660fc16d8771 : q11EdgeS003G027082F00AtanP3 = N3.frac (3577749863767817888545531747409091035687302587169205015238555991561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP3_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP3 = N3.frac (3577749863767817888545531747409091035687302587169205015238555991561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c139660fc16d8771
  have hBridge2 : q11EdgeS003G027082F00AtanP2 = N3.frac (233923210538359276647516410820989804303894641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f906731e9db125ca
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233923210538359276647516410820989804303894641 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3577749863767817888545531747409091035687302587169205015238555991561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP2 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (3577749863767817888545531747409091035687302587169205015238555991561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3577749863767817888545531747409091035687302587169205015238555991561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3577749863767817888545531747409091035687302587169205015238555991561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP2 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 2 q11EdgeS003G027082F00AtanP2 q11EdgeS003G027082F00AtanP3 q11EdgeS003G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05e4bec95af7e178 : q11EdgeS003G027082F00AtanP4 = N3.frac (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP4_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP4 = N3.frac (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05e4bec95af7e178
  have hBridge2 : q11EdgeS003G027082F00AtanP3 = N3.frac (3577749863767817888545531747409091035687302587169205015238555991561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c139660fc16d8771
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3577749863767817888545531747409091035687302587169205015238555991561 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP3 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP3 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 3 q11EdgeS003G027082F00AtanP3 q11EdgeS003G027082F00AtanP4 q11EdgeS003G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3be0875eb50e421d : q11EdgeS003G027082F00AtanP5 = N3.frac (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP5_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP5 = N3.frac (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3be0875eb50e421d
  have hBridge2 : q11EdgeS003G027082F00AtanP4 = N3.frac (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05e4bec95af7e178
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54720068428573560543160865446286449474768475428384867951024904688064839594832680828518881 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP4 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP4 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 4 q11EdgeS003G027082F00AtanP4 q11EdgeS003G027082F00AtanP5 q11EdgeS003G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19333760587fba24 : q11EdgeS003G027082F00AtanP6 = N3.frac (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanP6_exact : (q11EdgeS003G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G027082F00AtanP6 = N3.frac (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19333760587fba24
  have hBridge2 : q11EdgeS003G027082F00AtanP5 = N3.frac (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3be0875eb50e421d
  have hBridge3 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123671129989 : Int) * (-123671129989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15294548392756135140121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F00AtanDown ^ 2) = (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanDown) := pow_two q11EdgeS003G027082F00AtanDown
  have hBridge10 : (q11EdgeS003G027082F00AtanDown ^ 2) = N3.frac (15294548392756135140121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836918734635745483867785838690287596048180862108202941299555628377659652488756687358244877126011546457829124601 : Int) * (15294548392756135140121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F00AtanP5 * (q11EdgeS003G027082F00AtanDown ^ 2)) = N3.frac (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F00AtanP5 * (q11EdgeS003G027082F00AtanDown ^ 2)) = q11EdgeS003G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F00AtanDown ^ 2) 5 q11EdgeS003G027082F00AtanP5 q11EdgeS003G027082F00AtanP6 q11EdgeS003G027082F00AtanP5_exact hBridge19
def q11EdgeS003G027082F00AtanSeries : QI := ⟨((-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911 : Rat) / (4095 * 2 ^ 520)), ((-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G027082F00AtanShifted : QI := ⟨((178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809 : Rat) / (390529632568359375 * 2 ^ 520)), ((178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G027082F00AtanPositive : QI := ⟨((1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Rat) / (390529632568359375 * 2 ^ 520)), ((1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G027082F00AtanValue : QI := ⟨((790452727605 : Rat) / 549755813888), ((395226363803 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_45e3b9a2934a60f5 : q11EdgeS003G027082F00AtanSeries.lo = N3.frac (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_416300b0c9139cb4 : q11EdgeS003G027082F00AtanSeries.hi = N3.frac (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanSeries_exact : atser q11EdgeS003G027082F00AtanRatio = q11EdgeS003G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082F00AtanRatio q11EdgeS003G027082F00AtanDown q11EdgeS003G027082F00AtanUp q11EdgeS003G027082F00AtanH0 q11EdgeS003G027082F00AtanP6 q11EdgeS003G027082F00AtanSeries
    q11EdgeS003G027082F00AtanDown_exact q11EdgeS003G027082F00AtanUp_exact q11EdgeS003G027082F00AtanH0_exact q11EdgeS003G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00AtanDown = N3.frac (-123671129989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082F00AtanUp = N3.frac (-30917782497) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G027082F00AtanH0 = N3.frac (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a84bc710469c9953
  have hBridge7 : q11EdgeS003G027082F00AtanP6 = N3.frac (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19333760587fba24
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-123671129989 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123671129988 rfl
  have hBridge11 : q11EdgeS003G027082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-123671129989 : Int) * (810004276406553741810444133432981211576780273335867491113089356845576718274793827305727209924934206521837755132286435946743 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-100174144159120793614953780623612680236706704837811019149526176149821725325434059238901407422800829187034768582132947710751175834175827 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) = N3.frac (-100174144159120793614953780623612680236706704837811019149526176149821725325434059238901407422800829187034768582132947710751175834175827) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082F00AtanDown) = N3.frac (123671129989) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-123671129989) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (123671129989 : Int) * (12800294087690639460694995267080570728332350273641868507900125536801127839593568275954925117562579758740330901931746717939651903216721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) = N3.frac (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat)) = N3.frac (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-100174144159120793614953780623612680236706704837811019149526176149821725325434059238901407422800829187034768582132947710751175834175827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) - (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat))) = N3.frac (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-100174144159120793614953780623612680236706704837811019149526176149821725325434059238901407422800829187034768582132947710751175834175827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1583026834016217237562143615956861035079898495885443240673361898691150684292182923183968167318842908185355721869674659560138808780126350029346069 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1574340421312369949347261386937715120483392837850050331573457493535114714076106553567370178977933200186342792822417572236676441162017348138923063453214764486441 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) + (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat))) = N3.frac (-1574340421312369949347261386937715120483392837850050331573457493535114714076106553567370178977933200186342792822417572236676441162017348138923063453214764486441) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30917782497 : Int) * 1099511627776 - (-123671129989 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G027082F00AtanUp - q11EdgeS003G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1574340421312369949347261386937715120483392837850050331573457493535114714076106553567370178977933200186342792822417572236676441162017348138923063453214764486441 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) + (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F00AtanUp - q11EdgeS003G027082F00AtanDown)) = N3.frac (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082F00AtanSeries.lo = N3.frac (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e3b9a2934a60f5
  have hBridge53 : q11EdgeS003G027082F00AtanSeries.hi = N3.frac (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416300b0c9139cb4
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) - (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat))) = q11EdgeS003G027082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082F00AtanDown * q11EdgeS003G027082F00AtanH0) + (((-q11EdgeS003G027082F00AtanDown) * q11EdgeS003G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F00AtanUp - q11EdgeS003G027082F00AtanDown)) = q11EdgeS003G027082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_eb34b1153922abb7 : q11EdgeS003G027082F00AtanShifted.lo = N3.frac (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dfaeb63ad1fbd4a : q11EdgeS003G027082F00AtanShifted.hi = N3.frac (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanShifted_exact : atanS q11EdgeS003G027082F00AtanReduced = q11EdgeS003G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082F00AtanReduced q11EdgeS003G027082F00AtanRatio q11EdgeS003G027082F00AtanIndex q11EdgeS003G027082F00AtanSeries q11EdgeS003G027082F00AtanShifted
    q11EdgeS003G027082F00AtanIndex_exact q11EdgeS003G027082F00AtanRatio_exact q11EdgeS003G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082F00AtanSeries.lo = N3.frac (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e3b9a2934a60f5
  have hBridge9 : q11EdgeS003G027082F00AtanSeries.hi = N3.frac (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416300b0c9139cb4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1574340421313367256252691603797379270961445660302150667625865322776738932072281978498474254219539100131753663854574346341454336197540235588454543053733252509911 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082F00AtanSeries.lo) = N3.frac (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1574340421299586389033717398750207479827389821828009822179244436672346466326440656296903238763540546694297793200518080953734281041260488678516377924885506215721 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082F00AtanSeries.hi) = N3.frac (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082F00AtanShifted.lo = N3.frac (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb34b1153922abb7
  have hBridge21 : q11EdgeS003G027082F00AtanShifted.hi = N3.frac (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dfaeb63ad1fbd4a
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082F00AtanSeries.lo) = q11EdgeS003G027082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082F00AtanSeries.hi) = q11EdgeS003G027082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82118da96acb941a : q11EdgeS003G027082F00AtanPositive.lo = N3.frac (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cafe59a274f39a4 : q11EdgeS003G027082F00AtanPositive.hi = N3.frac (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F00AtanPositive_exact : atanP q11EdgeS003G027082F00AtanMagnitude = q11EdgeS003G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082F00AtanMagnitude q11EdgeS003G027082F00AtanReduced q11EdgeS003G027082F00AtanShifted q11EdgeS003G027082F00AtanPositive
    q11EdgeS003G027082F00AtanReduced_exact q11EdgeS003G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00AtanMagnitude = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (364568977331411229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315804057081411228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082F00AtanShifted.lo = N3.frac (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb34b1153922abb7
  have hBridge24 : q11EdgeS003G027082F00AtanShifted.hi = N3.frac (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dfaeb63ad1fbd4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (178241692621048020975441662053574752322007574893188497096352215440557051660773170607925057372848388506354532612680739895882508111219387332974635868689837501762443358755230503 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F00AtanShifted.hi) = N3.frac (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (178241692619733775060306702692936454485998861910402399505778024951886769163623545777017634850111652688359675551050021493940056295478052320195382894207626774967009299054062809 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F00AtanShifted.lo) = N3.frac (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082F00AtanPositive.lo = N3.frac (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82118da96acb941a
  have hBridge46 : q11EdgeS003G027082F00AtanPositive.hi = N3.frac (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cafe59a274f39a4
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F00AtanShifted.hi) = q11EdgeS003G027082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F00AtanShifted.lo) = q11EdgeS003G027082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082F00AtanValue_exact : atanI q11EdgeS003G027082F00AtanArgument = q11EdgeS003G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082F00AtanArgument q11EdgeS003G027082F00AtanMagnitude q11EdgeS003G027082F00AtanPositive q11EdgeS003G027082F00AtanValue
    q11EdgeS003G027082F00AtanMagnitude_exact q11EdgeS003G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00AtanArgument = N3.frac (364568977331411229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (364568977331411229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364568977331411229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F00AtanPositive.lo = N3.frac (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82118da96acb941a
  have hBridge10 : q11EdgeS003G027082F00AtanPositive.hi = N3.frac (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cafe59a274f39a4
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1580905455210 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 551132637439410532372917963681383158095871878280543267069609952884830381781412444118533510342173337139828366333779856681788280303253479770055078352135895570268836105899999232 rfl
  have hInt13 : (1927337669057178972658464576843279652853395408191532099075264359711499053265108797811039119690777734356070633387124086868683784203301712249489343402093339238554367525985316057 : Int) * 1099511627776 < ((1580905455210 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 789320816494059563397483217169518694736843039574091764223797862350536407846301786106165592465284415213459730816455992396486186252286588685282953695713576429731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G027082F00AtanPositive.lo) = N3.frac (1580905455210) 1099511627776 := root129_rdn_cert (1580905455210 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1580905455212 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 655707856323159153403295533909981699474721674689491894246100776867247298150617064168604308673712388854753036319137095423423120027786750847842016168778094583028829858494939135 rfl
  have hInt17 : (1927337669058493218580301803473585301168256127078572705930002124789442510918725461718123376161653041325188985962792094032392676504794226507659968709353250307626491745925731111 : Int) * 1099511627776 ≤ (1580905455212 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 684745597610310942367105646940920153357993243165143137047307038368119491477097166056094794133745363498535060831098753654851346527753317607496015879071377416971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G027082F00AtanPositive.hi) = N3.frac (1580905455212) 1099511627776 := root129_rup_cert (1580905455212 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082F00AtanValue.lo = N3.frac (790452727605) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G027082F00AtanValue.hi = N3.frac (395226363803) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580905455210 : Int) * 549755813888 = (790452727605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082F00AtanPositive.lo) = q11EdgeS003G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580905455212 : Int) * 274877906944 = (395226363803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082F00AtanPositive.hi) = q11EdgeS003G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082F00 : EV := ⟨⟨((757222318855 : Rat) / 1099511627776), ((757222318859 : Rat) / 1099511627776)⟩, ⟨((577606584413 : Rat) / 549755813888), ((1155213168827 : Rat) / 1099511627776)⟩, ⟨((790452727605 : Rat) / 549755813888), ((395226363803 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G027082F00AtU_exact : edge q11EdgeS003G027082F00U q11EdgeS003G027082Y = q11EdgeS003G027082F00 := by
  refine q11Edge082_exact q11EdgeS003G027082F00U q11EdgeS003G027082Y q11EdgeS003G027082F00LogArgument q11EdgeS003G027082F00AtanArgument q11EdgeS003G027082F00LogValue q11EdgeS003G027082F00AtanValue q11EdgeS003G027082F00
    q11EdgeS003G027082F00LogArgument_exact q11EdgeS003G027082F00AtanArgument_exact q11EdgeS003G027082F00LogValue_exact q11EdgeS003G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F00U = N3.frac (364568977331411229) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (364568977331411229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364568977331411229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082F00LogValue.lo = N3.frac (577606584413) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G027082F00LogValue.hi = N3.frac (1155213168827) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (577606584413 : Int) * (549755813888 : Int) = (577606584413 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) = N3.frac (577606584413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1155213168827 : Int) * (1099511627776 : Int) = (1155213168827 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) = N3.frac (1155213168827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082F00AtanValue.lo = N3.frac (790452727605) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G027082F00AtanValue.hi = N3.frac (395226363803) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((577606584413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (27850770525 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (27850770525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2828553530919176959007129600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (364568977331411229 : Int) * (27850770525 : Int) * (2828553530919176959007129600 : Int) = (406141077127642440531489009 : Int) * 128627722502605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (406141077127642440531489009) (2828553530919176959007129600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (790452727605 : Int) * (883922978412242799689728 : Int) = (481829552788159981265625 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.lo) = N3.frac (481829552788159981265625) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2828553530919176959007129600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2828553530919176959007129600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((406141077127642440531489009 : Int) * 883922978412242799689728 + (481829552788159981265625 : Int) * 2828553530919176959007129600) * (2828553530919176959007129600 : Int) = (1947995646049754380581489009 : Int) * 2828553530919176959007129600 * 883922978412242799689728 := rfl
  have hBridge57 : ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.lo)) = N3.frac (1947995646049754380581489009) (2828553530919176959007129600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1155213168827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (55701541051 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (55701541051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (364568977331411229 : Int) * (55701541051 : Int) * (141427676545958847950356480000 : Int) = (20307053856746691003905861679 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (20307053856746691003905861679) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (395226363803 : Int) * (441961489206121399844864 : Int) = (240914776394384771384375 : Int) * 25725544500521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.hi) = N3.frac (240914776394384771384375) (441961489206121399844864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((20307053856746691003905861679 : Int) * 441961489206121399844864 + (240914776394384771384375 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (97399782302949817846905861679 : Int) * 141427676545958847950356480000 * 441961489206121399844864 := rfl
  have hBridge77 : ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.hi)) = N3.frac (97399782302949817846905861679) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2828553530919176959007129600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (757222318855 : Int) * 2828553530919176959007129600 ≤ (1947995646049754380581489009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609066790673631509934505984 rfl
  have hInt80 : (1947995646049754380581489009 : Int) * 1099511627776 < ((757222318855 : Int)+1) * 2828553530919176959007129600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219486740245545449072623615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.lo))) = N3.frac (757222318855) 1099511627776 := root129_rdn_cert (757222318855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((757222318859 : Int)-1) * 141427676545958847950356480000 < (97399782302949817846905861679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114253333282985286386690555903 rfl
  have hInt84 : (97399782302949817846905861679 : Int) * 1099511627776 ≤ (757222318859 : Int) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27174343262973561563665924096 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.hi))) = N3.frac (757222318859) 1099511627776 := root129_rup_cert (757222318859 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082F00.g.lo = N3.frac (757222318855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (757222318855 : Int) * 1099511627776 = (757222318855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.lo))) = q11EdgeS003G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082F00.g.hi = N3.frac (757222318859) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (757222318859 : Int) * 1099511627776 = (757222318859 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F00AtanValue.hi))) = q11EdgeS003G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082F00.l.lo = N3.frac (577606584413) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (577606584413 : Int) * 549755813888 = (577606584413 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.lo) = q11EdgeS003G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082F00.l.hi = N3.frac (1155213168827) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1155213168827 : Int) * 1099511627776 = (1155213168827 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F00LogValue.hi) = q11EdgeS003G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082F00.a.lo = N3.frac (790452727605) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (790452727605 : Int) * 549755813888 = (790452727605 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G027082F00AtanValue.lo = q11EdgeS003G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082F00.a.hi = N3.frac (395226363803) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (395226363803 : Int) * 274877906944 = (395226363803 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G027082F00AtanValue.hi = q11EdgeS003G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082F00_exact : edge (q11EdgeS003G027082X + frequencyEdge 0) q11EdgeS003G027082Y = q11EdgeS003G027082F00 := by
  rw [q11EdgeS003G027082F00U_exact]
  exact q11EdgeS003G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
