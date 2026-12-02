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
def q11EdgeS003G027082E0U : Rat := ((300255116080108729 : Rat) / 128627722502605000)
def q11EdgeS003G027082E0LogArgument : Rat := ((92531152179268427505932536461995441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082E0AtanArgument : Rat := ((300255116080108729 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082E0U_exact : q11EdgeS003G027082X = q11EdgeS003G027082E0U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082E0U = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (300255116080108729 : Int) * 128627722502605000 = (300255116080108729 : Int) * 128627722502605000 := rfl
  have hBridge6 : q11EdgeS003G027082X = q11EdgeS003G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G027082E0LogArgument_exact : q11EdgeS003G027082E0U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082E0LogArgument := by
  have hBridge1 : q11EdgeS003G027082E0U = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (300255116080108729 : Int) * (300255116080108729 : Int) * (16545090996207156684231786025000000 : Int) = (90153134732279567443432536461995441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082E0U * q11EdgeS003G027082E0U) = N3.frac (90153134732279567443432536461995441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0U ^ 2) = (q11EdgeS003G027082E0U * q11EdgeS003G027082E0U) := pow_two q11EdgeS003G027082E0U
  have hBridge8 : (q11EdgeS003G027082E0U ^ 2) = N3.frac (90153134732279567443432536461995441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90153134732279567443432536461995441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082E0U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082E0LogArgument = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 = (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082E0U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082E0AtanArgument_exact : q11EdgeS003G027082E0U / q11EdgeS003G027082Y = q11EdgeS003G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G027082E0U = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (300255116080108729 : Int) * 25725544500521 * (48764920250000000 : Int) = (300255116080108729 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082E0U / q11EdgeS003G027082Y) = N3.frac (300255116080108729) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082E0AtanArgument = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (300255116080108729 : Int) * 48764920250000000 = (300255116080108729 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082E0U / q11EdgeS003G027082Y) = q11EdgeS003G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082E0LogK : Int := 3
def q11EdgeS003G027082E0LogDown : Rat := ((768650031721 : Rat) / 1099511627776)
def q11EdgeS003G027082E0LogUp : Rat := ((384325015861 : Rat) / 549755813888)
def q11EdgeS003G027082E0LogY : Rat := ((-330861596055 : Rat) / 1868161659497)
theorem q11EdgeS003G027082E0LogK_exact : logRed q11EdgeS003G027082E0LogArgument = q11EdgeS003G027082E0LogK := by
  have hBridge1 : q11EdgeS003G027082E0LogArgument = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3199382956439711210447692182174161 : Int) * 92531152179268427505932536461995441 + (-17893077245084133225245455583495034 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082E0LogArgument.num = (92531152179268427505932536461995441 : Int) ∧ q11EdgeS003G027082E0LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (3199382956439711210447692182174161) (-17893077245084133225245455583495034) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 92531152179268427505932536461995441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92531152179268427505932536461995441 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92531152179268427505932536461995441 = 116 := N3.log2 hInt5 hInt6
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
  have hInt21 : (92531152179268427505932536461995441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082E0LogArgument / pow2z (3 : Int)) = N3.frac (92531152179268427505932536461995441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (92531152179268427505932536461995441 : Int) * 3 ≤ (4 : Int) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251849455340823731377619543414013677 rfl
  have hBridge42 : (q11EdgeS003G027082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (132360727969657253473854288200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132360727969657253473854288199999999 rfl
  have hInt45 : (2 : Int) * 132360727969657253473854288200000000 ≤ (92531152179268427505932536461995441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12872000598490775570089032985986323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 113 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92531152179268427505932536461995441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G027082E0LogDown_exact : rdn (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK) = q11EdgeS003G027082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogArgument = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132360727969657253473854288200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92531152179268427505932536461995441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK) = N3.frac (92531152179268427505932536461995441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132360727969657253473854288200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (768650031721 : Int) * 132360727969657253473854288200000000 ≤ (92531152179268427505932536461995441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124498679715898993107203302800969216 rfl
  have hInt18 : (92531152179268427505932536461995441 : Int) * 1099511627776 < ((768650031721 : Int)+1) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7862048253758260366650985399030783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK)) = N3.frac (768650031721) 1099511627776 := root129_rdn_cert (768650031721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082E0LogDown = N3.frac (768650031721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768650031721 : Int) * 1099511627776 = (768650031721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK)) = q11EdgeS003G027082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082E0LogUp_exact : rup (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK) = q11EdgeS003G027082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogArgument = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132360727969657253473854288200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92531152179268427505932536461995441 : Int) * 1 * (132360727969657253473854288200000000 : Int) = (92531152179268427505932536461995441 : Int) * 16545090996207156684231786025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK) = N3.frac (92531152179268427505932536461995441) (132360727969657253473854288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132360727969657253473854288200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((768650031722 : Int)-1) * 132360727969657253473854288200000000 < (92531152179268427505932536461995441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124498679715898993107203302800969215 rfl
  have hInt18 : (92531152179268427505932536461995441 : Int) * 1099511627776 ≤ (768650031722 : Int) * 132360727969657253473854288200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862048253758260366650985399030784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK)) = N3.frac (768650031722) 1099511627776 := root129_rup_cert (768650031722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082E0LogUp = N3.frac (384325015861) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768650031722 : Int) * 549755813888 = (384325015861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082E0LogArgument / pow2z q11EdgeS003G027082E0LogK)) = q11EdgeS003G027082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082E0LogY_exact : logCoordinate q11EdgeS003G027082E0LogDown = q11EdgeS003G027082E0LogY := by
  have hBridge1 : q11EdgeS003G027082E0LogDown = N3.frac (768650031721) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((768650031721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-330861596055 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082E0LogDown - (1 : Rat)) = N3.frac (-330861596055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((768650031721 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1868161659497 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082E0LogDown + (1 : Rat)) = N3.frac (1868161659497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-330861596055 : Int) * 1099511627776 * (1868161659497 : Int) = (-330861596055 : Int) * 1099511627776 * (1868161659497 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082E0LogDown - (1 : Rat)) / (q11EdgeS003G027082E0LogDown + (1 : Rat))) = N3.frac (-330861596055) (1868161659497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082E0LogDown = ((q11EdgeS003G027082E0LogDown - (1 : Rat)) / (q11EdgeS003G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082E0LogDown = N3.frac (-330861596055) (1868161659497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt23 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-330861596055 : Int) * 1868161659497 = (-330861596055 : Int) * 1868161659497 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082E0LogDown = q11EdgeS003G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082E0LogH0 : Rat := ((5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964 : Rat) / 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539)
def q11EdgeS003G027082E0LogH1 : Rat := ((1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531 : Rat) / 4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513)
def q11EdgeS003G027082E0LogH2 : Rat := ((478343906753793670113564242319474990460796682727694759256820316829721706144 : Rat) / 2338026439406297377563465589948678080909702422606793919739564205948730985095)
def q11EdgeS003G027082E0LogH3 : Rat := ((19619399192886648212909006473993964128753133235313 : Rat) / 133983248774815221154949100598240155505388457014891)
def q11EdgeS003G027082E0LogH4 : Rat := ((39375532407856992597290324 : Rat) / 345512770615443912059007891)
def q11EdgeS003G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082E0LogP1 : Rat := ((109469395744061991563025 : Rat) / 3490027986014584970293009)
def q11EdgeS003G027082E0LogP2 : Rat := ((11983548604570057671427149528485086282547150625 : Rat) / 12180295343165020104995372781658195955035314274081)
def q11EdgeS003G027082E0LogP3 : Rat := ((1311831824611881489114945108532763071947831014366759024645503855640625 : Rat) / 42509571625569043228426647089975965107449134956487162177082985562704199729)
def q11EdgeS003G027082E0LogP4 : Rat := ((143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625 : Rat) / 148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561)
def q11EdgeS003G027082E0LogP5 : Rat := ((15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625 : Rat) / 517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049)
def q11EdgeS003G027082E0LogP6 : Rat := ((1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625 : Rat) / 1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441)
theorem q11EdgeS003G027082E0LogH6_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 6 0 = q11EdgeS003G027082E0LogH6 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082E0LogH5_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 5 1 = q11EdgeS003G027082E0LogH5 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3490027986014584970293009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH6)) = q11EdgeS003G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 5 0 q11EdgeS003G027082E0LogH6 q11EdgeS003G027082E0LogH5 q11EdgeS003G027082E0LogH6_exact hBridge32
theorem q11EdgeS003G027082E0LogH4_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 4 2 = q11EdgeS003G027082E0LogH4 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH4 = N3.frac (39375532407856992597290324) (345512770615443912059007891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38390307846160434673223099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (1 : Int) * (38390307846160434673223099 : Int) = (109469395744061991563025 : Int) * 3490027986014584970293009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH5) = N3.frac (109469395744061991563025) (38390307846160434673223099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38390307846160434673223099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345512770615443912059007891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38390307846160434673223099 + (109469395744061991563025 : Int) * 9) * (345512770615443912059007891 : Int) = (39375532407856992597290324 : Int) * 9 * 38390307846160434673223099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH5)) = N3.frac (39375532407856992597290324) (345512770615443912059007891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345512770615443912059007891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345512770615443912059007891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39375532407856992597290324 : Int) * 345512770615443912059007891 = (39375532407856992597290324 : Int) * 345512770615443912059007891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH5)) = q11EdgeS003G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 4 1 q11EdgeS003G027082E0LogH5 q11EdgeS003G027082E0LogH4 q11EdgeS003G027082E0LogH5_exact hBridge32
theorem q11EdgeS003G027082E0LogH3_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 3 3 = q11EdgeS003G027082E0LogH3 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH3 = N3.frac (19619399192886648212909006473993964128753133235313) (133983248774815221154949100598240155505388457014891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH4 = N3.frac (39375532407856992597290324) (345512770615443912059007891) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345512770615443912059007891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (39375532407856992597290324 : Int) * (133983248774815221154949100598240155505388457014891 : Int) = (478935082198759476487706388531084770840496518900 : Int) * 3490027986014584970293009 * 345512770615443912059007891 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH4) = N3.frac (478935082198759476487706388531084770840496518900) (133983248774815221154949100598240155505388457014891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133983248774815221154949100598240155505388457014891 + (478935082198759476487706388531084770840496518900 : Int) * 7) * (133983248774815221154949100598240155505388457014891 : Int) = (19619399192886648212909006473993964128753133235313 : Int) * 7 * 133983248774815221154949100598240155505388457014891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH4)) = N3.frac (19619399192886648212909006473993964128753133235313) (133983248774815221154949100598240155505388457014891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19619399192886648212909006473993964128753133235313 : Int) * 133983248774815221154949100598240155505388457014891 = (19619399192886648212909006473993964128753133235313 : Int) * 133983248774815221154949100598240155505388457014891 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH4)) = q11EdgeS003G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 3 2 q11EdgeS003G027082E0LogH4 q11EdgeS003G027082E0LogH3 q11EdgeS003G027082E0LogH4_exact hBridge32
theorem q11EdgeS003G027082E0LogH2_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 2 4 = q11EdgeS003G027082E0LogH2 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH2 = N3.frac (478343906753793670113564242319474990460796682727694759256820316829721706144) (2338026439406297377563465589948678080909702422606793919739564205948730985095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH3 = N3.frac (19619399192886648212909006473993964128753133235313) (133983248774815221154949100598240155505388457014891) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133983248774815221154949100598240155505388457014891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467605287881259475512693117989735616181940484521358783947912841189746197019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (19619399192886648212909006473993964128753133235313 : Int) * (467605287881259475512693117989735616181940484521358783947912841189746197019 : Int) = (2147723774506838920174224865947874855771239641267195061781495127995101825 : Int) * 3490027986014584970293009 * 133983248774815221154949100598240155505388457014891 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH3) = N3.frac (2147723774506838920174224865947874855771239641267195061781495127995101825) (467605287881259475512693117989735616181940484521358783947912841189746197019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467605287881259475512693117989735616181940484521358783947912841189746197019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2338026439406297377563465589948678080909702422606793919739564205948730985095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467605287881259475512693117989735616181940484521358783947912841189746197019 + (2147723774506838920174224865947874855771239641267195061781495127995101825 : Int) * 5) * (2338026439406297377563465589948678080909702422606793919739564205948730985095 : Int) = (478343906753793670113564242319474990460796682727694759256820316829721706144 : Int) * 5 * 467605287881259475512693117989735616181940484521358783947912841189746197019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH3)) = N3.frac (478343906753793670113564242319474990460796682727694759256820316829721706144) (2338026439406297377563465589948678080909702422606793919739564205948730985095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2338026439406297377563465589948678080909702422606793919739564205948730985095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2338026439406297377563465589948678080909702422606793919739564205948730985095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478343906753793670113564242319474990460796682727694759256820316829721706144 : Int) * 2338026439406297377563465589948678080909702422606793919739564205948730985095 = (478343906753793670113564242319474990460796682727694759256820316829721706144 : Int) * 2338026439406297377563465589948678080909702422606793919739564205948730985095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH3)) = q11EdgeS003G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 2 3 q11EdgeS003G027082E0LogH3 q11EdgeS003G027082E0LogH2 q11EdgeS003G027082E0LogH3_exact hBridge32
theorem q11EdgeS003G027082E0LogH1_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 1 5 = q11EdgeS003G027082E0LogH1 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH1 = N3.frac (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531) (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH2 = N3.frac (478343906753793670113564242319474990460796682727694759256820316829721706144) (2338026439406297377563465589948678080909702422606793919739564205948730985095) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2338026439406297377563465589948678080909702422606793919739564205948730985095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (478343906753793670113564242319474990460796682727694759256820316829721706144 : Int) * (1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171 : Int) = (10472803686038345386685420397659362257139742217019297748253739082542740058019252482495127261145120 : Int) * 3490027986014584970293009 * 2338026439406297377563465589948678080909702422606793919739564205948730985095 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH2) = N3.frac (10472803686038345386685420397659362257139742217019297748253739082542740058019252482495127261145120) (1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171 + (10472803686038345386685420397659362257139742217019297748253739082542740058019252482495127261145120 : Int) * 3) * (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 : Int) = (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531 : Int) * 3 * 1631955541114002223699582770823145682621512210844941530395527063693223370110540980009302547872340171 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH2)) = N3.frac (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531) (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531 : Int) * 4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 = (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531 : Int) * 4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH2)) = q11EdgeS003G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 1 4 q11EdgeS003G027082E0LogH2 q11EdgeS003G027082E0LogH1 q11EdgeS003G027082E0LogH2_exact hBridge32
theorem q11EdgeS003G027082E0LogH0_exact : hsum (q11EdgeS003G027082E0LogY ^ 2) 0 6 = q11EdgeS003G027082E0LogH0 := by
  have hBridge1 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt2 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge6 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge8 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E0LogH0 = N3.frac (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964) (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E0LogH1 = N3.frac (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531) (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513) := rfl
  have hInt19 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109469395744061991563025 : Int) * (1663373952172117259859639032016123769392931437495999423640288280940851590284598737456787929655775531 : Int) * (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) = (60696180480231315957712644077174806072088927898991627932823888008338498666377866162185391050296804398475351779795079780425 : Int) * 3490027986014584970293009 * 4895866623342006671098748312469437047864536632534824591186581191079670110331622940027907643617020513 := rfl
  have hBridge23 : ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH1) = N3.frac (60696180480231315957712644077174806072088927898991627932823888008338498666377866162185391050296804398475351779795079780425) (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 + (60696180480231315957712644077174806072088927898991627932823888008338498666377866162185391050296804398475351779795079780425 : Int) * 1) * (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) = (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964 : Int) * 1 * 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH1)) = N3.frac (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964) (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964 : Int) * 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 = (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964 : Int) * 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082E0LogY ^ 2) * q11EdgeS003G027082E0LogH1)) = q11EdgeS003G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 0 5 q11EdgeS003G027082E0LogH1 q11EdgeS003G027082E0LogH0 q11EdgeS003G027082E0LogH1_exact hBridge32
theorem q11EdgeS003G027082E0LogP0_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082E0LogP0 := by
  have hBridge1 : q11EdgeS003G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082E0LogP1_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082E0LogP1 := by
  have hBridge1 : q11EdgeS003G027082E0LogP1 = N3.frac (109469395744061991563025) (3490027986014584970293009) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (109469395744061991563025 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP0 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109469395744061991563025 : Int) * 3490027986014584970293009 = (109469395744061991563025 : Int) * 3490027986014584970293009 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP0 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 0 q11EdgeS003G027082E0LogP0 q11EdgeS003G027082E0LogP1 q11EdgeS003G027082E0LogP0_exact hBridge19
theorem q11EdgeS003G027082E0LogP2_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082E0LogP2 := by
  have hBridge1 : q11EdgeS003G027082E0LogP2 = N3.frac (11983548604570057671427149528485086282547150625) (12180295343165020104995372781658195955035314274081) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP1 = N3.frac (109469395744061991563025) (3490027986014584970293009) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12180295343165020104995372781658195955035314274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109469395744061991563025 : Int) * (109469395744061991563025 : Int) * (12180295343165020104995372781658195955035314274081 : Int) = (11983548604570057671427149528485086282547150625 : Int) * 3490027986014584970293009 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP1 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (11983548604570057671427149528485086282547150625) (12180295343165020104995372781658195955035314274081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12180295343165020104995372781658195955035314274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12180295343165020104995372781658195955035314274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11983548604570057671427149528485086282547150625 : Int) * 12180295343165020104995372781658195955035314274081 = (11983548604570057671427149528485086282547150625 : Int) * 12180295343165020104995372781658195955035314274081 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP1 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 1 q11EdgeS003G027082E0LogP1 q11EdgeS003G027082E0LogP2 q11EdgeS003G027082E0LogP1_exact hBridge19
theorem q11EdgeS003G027082E0LogP3_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082E0LogP3 := by
  have hBridge1 : q11EdgeS003G027082E0LogP3 = N3.frac (1311831824611881489114945108532763071947831014366759024645503855640625) (42509571625569043228426647089975965107449134956487162177082985562704199729) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP2 = N3.frac (11983548604570057671427149528485086282547150625) (12180295343165020104995372781658195955035314274081) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (12180295343165020104995372781658195955035314274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42509571625569043228426647089975965107449134956487162177082985562704199729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11983548604570057671427149528485086282547150625 : Int) * (109469395744061991563025 : Int) * (42509571625569043228426647089975965107449134956487162177082985562704199729 : Int) = (1311831824611881489114945108532763071947831014366759024645503855640625 : Int) * 12180295343165020104995372781658195955035314274081 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP2 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (1311831824611881489114945108532763071947831014366759024645503855640625) (42509571625569043228426647089975965107449134956487162177082985562704199729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42509571625569043228426647089975965107449134956487162177082985562704199729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42509571625569043228426647089975965107449134956487162177082985562704199729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1311831824611881489114945108532763071947831014366759024645503855640625 : Int) * 42509571625569043228426647089975965107449134956487162177082985562704199729 = (1311831824611881489114945108532763071947831014366759024645503855640625 : Int) * 42509571625569043228426647089975965107449134956487162177082985562704199729 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP2 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 2 q11EdgeS003G027082E0LogP2 q11EdgeS003G027082E0LogP3 q11EdgeS003G027082E0LogP2_exact hBridge19
theorem q11EdgeS003G027082E0LogP4_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082E0LogP4 := by
  have hBridge1 : q11EdgeS003G027082E0LogP4 = N3.frac (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625) (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP3 = N3.frac (1311831824611881489114945108532763071947831014366759024645503855640625) (42509571625569043228426647089975965107449134956487162177082985562704199729) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (42509571625569043228426647089975965107449134956487162177082985562704199729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1311831824611881489114945108532763071947831014366759024645503855640625 : Int) * (109469395744061991563025 : Int) * (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 : Int) = (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625 : Int) * 42509571625569043228426647089975965107449134956487162177082985562704199729 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP3 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625) (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625 : Int) * 148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 = (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625 : Int) * 148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP3 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 3 q11EdgeS003G027082E0LogP3 q11EdgeS003G027082E0LogP4 q11EdgeS003G027082E0LogP3_exact hBridge19
theorem q11EdgeS003G027082E0LogP5_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082E0LogP5 := by
  have hBridge1 : q11EdgeS003G027082E0LogP5 = N3.frac (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625) (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP4 = N3.frac (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625) (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143605437158092976441585582588306371884011282481403739803441277505942724049049826306437890625 : Int) * (109469395744061991563025 : Int) * (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 : Int) = (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625 : Int) * 148359594646727474881780251893013243874682928258631048217775187608474851828230998182663867988394561 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP4 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625) (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625 : Int) * 517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 = (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625 : Int) * 517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP4 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 4 q11EdgeS003G027082E0LogP4 q11EdgeS003G027082E0LogP5 q11EdgeS003G027082E0LogP4_exact hBridge19
theorem q11EdgeS003G027082E0LogP6_exact : (q11EdgeS003G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082E0LogP6 := by
  have hBridge1 : q11EdgeS003G027082E0LogP6 = N3.frac (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625) (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441) := rfl
  have hBridge2 : q11EdgeS003G027082E0LogP5 = N3.frac (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625) (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049) := rfl
  have hBridge3 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hInt4 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge8 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge10 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge9.trans hBridge8
  have hInt11 : (517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15720400431258305055939119636841994443361620285198417086592274998689465101789217666303838119283553347459927744140625 : Int) * (109469395744061991563025 : Int) * (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 : Int) = (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625 : Int) * 517779137310858490933130497895915188199374087697487456171192083615435673042985515935852841431408884681382998315759671924049 * 3490027986014584970293009 := rfl
  have hBridge15 : (q11EdgeS003G027082E0LogP5 * (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625) (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625 : Int) * 1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 = (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625 : Int) * 1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 := rfl
  have hBridge19 : (q11EdgeS003G027082E0LogP5 * (q11EdgeS003G027082E0LogY ^ 2)) = q11EdgeS003G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0LogY ^ 2) 5 q11EdgeS003G027082E0LogP5 q11EdgeS003G027082E0LogP6 q11EdgeS003G027082E0LogP5_exact hBridge19
def q11EdgeS003G027082E0LogPositive : QI := ⟨((1892760807927 : Rat) / 1099511627776), ((236595101087 : Rat) / 137438953472)⟩
theorem q11EdgeS003G027082E0LogPositive_exact : logPos q11EdgeS003G027082E0LogArgument q11EdgeS003G027082E0LogK = q11EdgeS003G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082E0LogArgument q11EdgeS003G027082E0LogK q11EdgeS003G027082E0LogDown q11EdgeS003G027082E0LogUp q11EdgeS003G027082E0LogY q11EdgeS003G027082E0LogH0 q11EdgeS003G027082E0LogP6 q11EdgeS003G027082E0LogPositive
    q11EdgeS003G027082E0LogDown_exact q11EdgeS003G027082E0LogUp_exact q11EdgeS003G027082E0LogY_exact q11EdgeS003G027082E0LogH0_exact q11EdgeS003G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0LogDown = N3.frac (768650031721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082E0LogUp = N3.frac (384325015861) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082E0LogY = N3.frac (-330861596055) (1868161659497) := rfl
  have hBridge7 : q11EdgeS003G027082E0LogH0 = N3.frac (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964) (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539) := rfl
  have hBridge8 : q11EdgeS003G027082E0LogP6 = N3.frac (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625) (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (768650031721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768650031720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1868161659497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1868161659496 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-330861596055 : Int) * 1 < (0 : Int) * 1868161659497 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330861596054 rfl
  have hBridge16 : q11EdgeS003G027082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082E0LogY) = N3.frac (330861596055) (1868161659497) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-330861596055) (1868161659497))
  have hInt18 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-330861596055 : Int) * (5756266690899674716222148120932241876265203892571353645815936807778130902139218541456566646795794535893688333253151470944964 : Int) * (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) = (-1904527584669299720489589127232260701690413182356156825226504024976494128606498860436768825219336031807633707740870426035521748104517020 : Int) * 1868161659497 * 5695570510419443400264435476855067070193114964672362017883112919769792403472840675294381255745497731495212981473356391164539 := rfl
  have hBridge22 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0) = N3.frac (-1904527584669299720489589127232260701690413182356156825226504024976494128606498860436768825219336031807633707740870426035521748104517020) (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1904527584669299720489589127232260701690413182356156825226504024976494128606498860436768825219336031807633707740870426035521748104517020 : Int) * (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) = (-3809055169338599440979178254464521403380826364712313650453008049952988257212997720873537650438672063615267415481740852071043496209034040 : Int) * 1 * 10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) = N3.frac (-3809055169338599440979178254464521403380826364712313650453008049952988257212997720873537650438672063615267415481740852071043496209034040) (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3375887082852092356248693698070400641282204133981612077377167831486838664028713036762259822113759463918705632470555944085367934616255156942136543057711664319177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330861596055 : Int) * (1720902736064538196249388131494347778204132510311946017291317264352267858489500500953032093153190096943197731270160267146912839629150390625 : Int) * (3375887082852092356248693698070400641282204133981612077377167831486838664028713036762259822113759463918705632470555944085367934616255156942136543057711664319177 : Int) = (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 1868161659497 * 1807063679789384708378371391255680437785995133947865962388364404485308813951798673665112340956248385602613518162379236345662232731038522654323673441 := rfl
  have hBridge32 : ((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) = N3.frac (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375) (3375887082852092356248693698070400641282204133981612077377167831486838664028713036762259822113759463918705632470555944085367934616255156942136543057711664319177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1868161659497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-330861596055 : Int) * (-330861596055 : Int) * (3490027986014584970293009 : Int) = (109469395744061991563025 : Int) * 1868161659497 * 1868161659497 := rfl
  have hBridge37 : (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) = N3.frac (109469395744061991563025) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082E0LogY ^ 2) = (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogY) := pow_two q11EdgeS003G027082E0LogY
  have hBridge39 : (q11EdgeS003G027082E0LogY ^ 2) = N3.frac (109469395744061991563025) (3490027986014584970293009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3490027986014584970293009 - (109469395744061991563025 : Int) * 1) * (3490027986014584970293009 : Int) = (3380558590270522978729984 : Int) * 1 * 3490027986014584970293009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2)) = N3.frac (3380558590270522978729984) (3490027986014584970293009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3375887082852092356248693698070400641282204133981612077377167831486838664028713036762259822113759463918705632470555944085367934616255156942136543057711664319177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3490027986014584970293009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3269997869200824432047574193105496017886288182299523054146780728076183334138468064013552199028427346277214284834915348048633668667514995337622468403111344996352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3380558590270522978729984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 3490027986014584970293009 * (3269997869200824432047574193105496017886288182299523054146780728076183334138468064013552199028427346277214284834915348048633668667514995337622468403111344996352 : Int) = (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 3375887082852092356248693698070400641282204133981612077377167831486838664028713036762259822113759463918705632470555944085367934616255156942136543057711664319177 * (3380558590270522978729984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))) = N3.frac (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375) (3269997869200824432047574193105496017886288182299523054146780728076183334138468064013552199028427346277214284834915348048633668667514995337622468403111344996352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3269997869200824432047574193105496017886288182299523054146780728076183334138468064013552199028427346277214284834915348048633668667514995337622468403111344996352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) = (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 1 * 3269997869200824432047574193105496017886288182299523054146780728076183334138468064013552199028427346277214284834915348048633668667514995337622468403111344996352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2)))) = N3.frac (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375) (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G027082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G027082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((384325015861 : Int) * 1099511627776 - (768650031721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (768650031721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (768650031721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (768650031721 : Int) = (1 : Int) * 1099511627776 * (768650031721 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) / q11EdgeS003G027082E0LogDown) = N3.frac (1) (768650031721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3809055169338599440979178254464521403380826364712313650453008049952988257212997720873537650438672063615267415481740852071043496209034040 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 - (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883) * (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) = (-585306099365832621788260453421607662555768490508818532968597482923845671778516457447196304095504301828372812988825178080377326125810114551338035024942691923255 : Int) * 10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) = N3.frac (-585306099365832621788260453421607662555768490508818532968597482923845671778516457447196304095504301828372812988825178080377326125810114551338035024942691923255) (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-585306099365832621788260453421607662555768490508818532968597482923845671778516457447196304095504301828372812988825178080377326125810114551338035024942691923255 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) * (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Int) = (1342095663950222870983569889038908806813706610022278047256779898348474623026230511170987261559099008551315942993107206414038962031004472034842739598111817488076677594312683613 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogK : Rat) * L2.lo)) = N3.frac (1342095663950222870983569889038908806813706610022278047256779898348474623026230511170987261559099008551315942993107206414038962031004472034842739598111817488076677594312683613) (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3809055169338599440979178254464521403380826364712313650453008049952988257212997720873537650438672063615267415481740852071043496209034040 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 + (569380625909729517097583372003394118107862423958524205214005857976967699418713017205042246932301913089446578043500208383872763285672952545814208984375 : Int) * 10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883) * (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) = (-585306098227071369968801419226440918548980254293093685051549072495833955824581058609770269685419807963768986809932021993376909358064587979992129933314273954505 : Int) * 10640246456527362712173072189071442632405207436666024356219267823169376395683006221926633415733319807956346006580722591808456246618976883 * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) = N3.frac (-585306098227071369968801419226440918548980254293093685051549072495833955824581058609770269685419807963768986809932021993376909358064587979992129933314273954505) (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (768650031721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-585306098227071369968801419226440918548980254293093685051549072495833955824581058609770269685419807963768986809932021993376909358064587979992129933314273954505 : Int) * 768650031721 + (1 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) * (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) = (-585306098224944265477646107118087140226645582015509602863420417792855572254866902033738950770806773671081609102519937318168791629907931010660910557118084008649 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 * 768650031721 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) / q11EdgeS003G027082E0LogDown)) = N3.frac (-585306098224944265477646107118087140226645582015509602863420417792855572254866902033738950770806773671081609102519937318168791629907931010660910557118084008649) (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-585306098224944265477646107118087140226645582015509602863420417792855572254866902033738950770806773671081609102519937318168791629907931010660910557118084008649 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176) * (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Int) = (1342095664494240832636096431276820869924627644731715977426842200653905695311343715414442971171900193326340133983959506000155922519874404477865503313295972192939479004322385827 : Int) * 1634998934600412216023787096552748008943144091149761527073390364038091667069234032006776099514213673138607142417457674024316834333757497668811234201555672498176 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) / q11EdgeS003G027082E0LogDown)) + ((q11EdgeS003G027082E0LogK : Rat) * L2.hi)) = N3.frac (1342095664494240832636096431276820869924627644731715977426842200653905695311343715414442971171900193326340133983959506000155922519874404477865503313295972192939479004322385827) (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1892760807927 : Int) * 779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 ≤ (1342095663950222870983569889038908806813706610022278047256779898348474623026230511170987261559099008551315942993107206414038962031004472034842739598111817488076677594312683613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749586359280070668755483559406674108689262604040780620531978905648306134278045193717232075292721204753564243575742222458831362890461425076532955396429877224686519252510834688 rfl
  have hInt115 : (1342095663950222870983569889038908806813706610022278047256779898348474623026230511170987261559099008551315942993107206414038962031004472034842739598111817488076677594312683613 : Int) * 1099511627776 < ((1892760807927 : Int)+1) * 779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30041886359926916552489871490441602972621747284140761930231923150985317685967921215198239493338018964414778649379120211760389320993680547099110472689610775313480747489165311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogK : Rat) * L2.lo))) = N3.frac (1892760807927) 1099511627776 := root129_rdn_cert (1892760807927 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1892760808696 : Int)-1) * 779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 < (1342095664494240832636096431276820869924627644731715977426842200653905695311343715414442971171900193326340133983959506000155922519874404477865503313295972192939479004322385827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149168263712930511283399001057036868334374577822581400732778201366410196069110797342951678647433975475201418206821369683221815664051612431465555058970734295882180520681930751 rfl
  have hInt119 : (1342095664494240832636096431276820869924627644731715977426842200653905695311343715414442971171900193326340133983959506000155922519874404477865503313295972192939479004322385827 : Int) * 1099511627776 ≤ (1892760808696 : Int) * 779628245639997585307973430897115711661884351324921382462210828799291451964013114932430314786059223717979022225121342670591752211455105623632065869119488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630459981927067074024574429840078843327509773502339981729432627432881255894902317589478636138625248242777604018299972987369936547403493192166510810148753704117819479318069248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) / q11EdgeS003G027082E0LogDown)) + ((q11EdgeS003G027082E0LogK : Rat) * L2.hi))) = N3.frac (1892760808696) 1099511627776 := root129_rup_cert (1892760808696 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082E0LogPositive.lo = N3.frac (1892760807927) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082E0LogPositive.hi = N3.frac (236595101087) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1892760807927 : Int) * 1099511627776 = (1892760807927 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogK : Rat) * L2.lo))) = q11EdgeS003G027082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1892760808696 : Int) * 137438953472 = (236595101087 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082E0LogY * q11EdgeS003G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082E0LogY) * q11EdgeS003G027082E0LogP6) / ((1 : Rat) - (q11EdgeS003G027082E0LogY ^ 2))))) + ((q11EdgeS003G027082E0LogUp - q11EdgeS003G027082E0LogDown) / q11EdgeS003G027082E0LogDown)) + ((q11EdgeS003G027082E0LogK : Rat) * L2.hi))) = q11EdgeS003G027082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082E0LogValue : QI := ⟨((1892760807927 : Rat) / 1099511627776), ((236595101087 : Rat) / 137438953472)⟩
theorem q11EdgeS003G027082E0LogValue_exact : logI q11EdgeS003G027082E0LogArgument = q11EdgeS003G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082E0LogArgument q11EdgeS003G027082E0LogK q11EdgeS003G027082E0LogPositive q11EdgeS003G027082E0LogValue q11EdgeS003G027082E0LogK_exact q11EdgeS003G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0LogArgument = N3.frac (92531152179268427505932536461995441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (92531152179268427505932536461995441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92531152179268427505932536461995440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082E0LogPositive.lo = N3.frac (1892760807927) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082E0LogPositive.hi = N3.frac (236595101087) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G027082E0LogValue.lo = N3.frac (1892760807927) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082E0LogValue.hi = N3.frac (236595101087) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1892760807927 : Int) * 1099511627776 = (1892760807927 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082E0LogPositive.lo = q11EdgeS003G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (236595101087 : Int) * 137438953472 = (236595101087 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G027082E0LogPositive.hi = q11EdgeS003G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082E0AtanMagnitude : Rat := ((300255116080108729 : Rat) / 48764920250000000)
def q11EdgeS003G027082E0AtanReduced : Rat := ((48764920250000000 : Rat) / 300255116080108729)
def q11EdgeS003G027082E0AtanRatio : Rat := ((-105195435080108729 : Rat) / 1249785384570434916)
def q11EdgeS003G027082E0AtanDown : Rat := ((-23136693205 : Rat) / 274877906944)
def q11EdgeS003G027082E0AtanUp : Rat := ((-92546772819 : Rat) / 1099511627776)
def q11EdgeS003G027082E0AtanIndex : Nat := 1
theorem q11EdgeS003G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082E0AtanArgument = q11EdgeS003G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082E0AtanArgument = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (300255116080108729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300255116080108729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082E0AtanMagnitude = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (300255116080108729 : Int) * 48764920250000000 = (300255116080108729 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082E0AtanArgument = q11EdgeS003G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082E0AtanMagnitude = q11EdgeS003G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G027082E0AtanMagnitude = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (300255116080108729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251490195830108728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (300255116080108729 : Int) = (48764920250000000 : Int) * 1 * (300255116080108729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082E0AtanMagnitude) = N3.frac (48764920250000000) (300255116080108729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082E0AtanReduced = N3.frac (48764920250000000) (300255116080108729) := rfl
  have hInt14 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 300255116080108729 = (48764920250000000 : Int) * 300255116080108729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082E0AtanMagnitude) = q11EdgeS003G027082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082E0AtanIndex_exact : atIdx q11EdgeS003G027082E0AtanReduced = q11EdgeS003G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G027082E0AtanReduced = N3.frac (48764920250000000) (300255116080108729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (300255116080108729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300255116080108728 rfl
  have hInt12 : (1 : Int) * 300255116080108729 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89864245919891271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (300255116080108729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300255116080108728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 300255116080108729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510645986240326186 rfl
  have hBridge25 : q11EdgeS003G027082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082E0AtanIndex]
theorem q11EdgeS003G027082E0AtanRatio_exact : (q11EdgeS003G027082E0AtanReduced - (q11EdgeS003G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082E0AtanReduced * ((q11EdgeS003G027082E0AtanIndex : Rat) / 4)) = q11EdgeS003G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G027082E0AtanReduced = N3.frac (48764920250000000) (300255116080108729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1201020464320434916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 300255116080108729) * (1201020464320434916 : Int) = (-105195435080108729 : Int) * 300255116080108729 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082E0AtanReduced - ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-105195435080108729) (1201020464320434916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (300255116080108729 : Int) = (12191230062500000 : Int) * 300255116080108729 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082E0AtanReduced * ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (300255116080108729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 300255116080108729 + (12191230062500000 : Int) * 1) * (300255116080108729 : Int) = (312446346142608729 : Int) * 1 * 300255116080108729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082E0AtanReduced * ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (312446346142608729) (300255116080108729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1201020464320434916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (300255116080108729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1249785384570434916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312446346142608729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-105195435080108729 : Int) * 300255116080108729 * (1249785384570434916 : Int) = (-105195435080108729 : Int) * 1201020464320434916 * (312446346142608729 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082E0AtanReduced - ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082E0AtanReduced * ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-105195435080108729) (1249785384570434916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082E0AtanRatio = N3.frac (-105195435080108729) (1249785384570434916) := rfl
  have hInt35 : (1249785384570434916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1249785384570434916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-105195435080108729 : Int) * 1249785384570434916 = (-105195435080108729 : Int) * 1249785384570434916 := rfl
  have hBridge38 : ((q11EdgeS003G027082E0AtanReduced - ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082E0AtanReduced * ((q11EdgeS003G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082E0AtanDown_exact : rdn q11EdgeS003G027082E0AtanRatio = q11EdgeS003G027082E0AtanDown := by
  have hBridge1 : q11EdgeS003G027082E0AtanRatio = N3.frac (-105195435080108729) (1249785384570434916) := rfl
  have hInt2 : 0 < (1249785384570434916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92546772820 : Int) * 1249785384570434916 ≤ (-105195435080108729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61491877791326416 rfl
  have hInt4 : (-105195435080108729 : Int) * 1099511627776 < ((-92546772820 : Int)+1) * 1249785384570434916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188293506779108499 rfl
  have hBridge5 : (rdn q11EdgeS003G027082E0AtanRatio) = N3.frac (-92546772820) 1099511627776 := root129_rdn_cert (-92546772820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92546772820 : Int) * 274877906944 = (-23136693205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082E0AtanRatio) = q11EdgeS003G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082E0AtanUp_exact : rup q11EdgeS003G027082E0AtanRatio = q11EdgeS003G027082E0AtanUp := by
  have hBridge1 : q11EdgeS003G027082E0AtanRatio = N3.frac (-105195435080108729) (1249785384570434916) := rfl
  have hInt2 : 0 < (1249785384570434916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92546772819 : Int)-1) * 1249785384570434916 < (-105195435080108729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61491877791326415 rfl
  have hInt4 : (-105195435080108729 : Int) * 1099511627776 ≤ (-92546772819 : Int) * 1249785384570434916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1188293506779108500 rfl
  have hBridge5 : (rup q11EdgeS003G027082E0AtanRatio) = N3.frac (-92546772819) 1099511627776 := root129_rup_cert (-92546772819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082E0AtanUp = N3.frac (-92546772819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92546772819 : Int) * 1099511627776 = (-92546772819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082E0AtanRatio) = q11EdgeS003G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082E0AtanH0 : Rat := ((1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G027082E0AtanH1 : Rat := ((7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G027082E0AtanH2 : Rat := ((297427426253564888157557451269602101837745104082397756990756814404157133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G027082E0AtanH3 : Rat := ((562093749337396654987213684842727961363936481679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G027082E0AtanH4 : Rat := ((826318741832896919062271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082E0AtanP1 : Rat := ((535306572462293172025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G027082E0AtanP2 : Rat := ((286553126521328330565133073500936242600625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G027082E0AtanP3 : Rat := ((153393771986486107334530236053063348232086221206627866497515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G027082E0AtanP4 : Rat := ((82112694319148401863383685885190751679203006955031981979366555092082225063250390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G027082E0AtanP5 : Rat := ((43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G027082E0AtanP6 : Rat := ((23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G027082E0AtanH6_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 6 0 = q11EdgeS003G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082E0AtanH5_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 5 1 = q11EdgeS003G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-535306572462293172025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH6)) = q11EdgeS003G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 5 0 q11EdgeS003G027082E0AtanH6 q11EdgeS003G027082E0AtanH5 q11EdgeS003G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2551731cd6bc1983 : q11EdgeS003G027082E0AtanH4 = N3.frac (826318741832896919062271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanH4_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 4 2 = q11EdgeS003G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH4 = N3.frac (826318741832896919062271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2551731cd6bc1983
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-535306572462293172025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-535306572462293172025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH5) = N3.frac (-535306572462293172025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-535306572462293172025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826318741832896919062271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH5)) = N3.frac (826318741832896919062271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826318741832896919062271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826318741832896919062271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH5)) = q11EdgeS003G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 4 1 q11EdgeS003G027082E0AtanH5 q11EdgeS003G027082E0AtanH4 q11EdgeS003G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5340dad2d4154837 : q11EdgeS003G027082E0AtanH3 = N3.frac (562093749337396654987213684842727961363936481679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanH3_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 3 3 = q11EdgeS003G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH3 = N3.frac (562093749337396654987213684842727961363936481679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5340dad2d4154837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH4 = N3.frac (826318741832896919062271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2551731cd6bc1983
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-535306572462293172025 : Int) * (826318741832896919062271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-442333853451922558838222722753158949090168775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH4) = N3.frac (-442333853451922558838222722753158949090168775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-442333853451922558838222722753158949090168775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562093749337396654987213684842727961363936481679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH4)) = N3.frac (562093749337396654987213684842727961363936481679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562093749337396654987213684842727961363936481679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562093749337396654987213684842727961363936481679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH4)) = q11EdgeS003G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 3 2 q11EdgeS003G027082E0AtanH4 q11EdgeS003G027082E0AtanH3 q11EdgeS003G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_896e78f63e19b3e7 : q11EdgeS003G027082E0AtanH2 = N3.frac (297427426253564888157557451269602101837745104082397756990756814404157133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanH2_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 2 4 = q11EdgeS003G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH2 = N3.frac (297427426253564888157557451269602101837745104082397756990756814404157133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_896e78f63e19b3e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH3 = N3.frac (562093749337396654987213684842727961363936481679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5340dad2d4154837
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535306572462293172025 : Int) * (562093749337396654987213684842727961363936481679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-300892478360281177142082403054312614308710654946422135944003207829975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH3) = N3.frac (-300892478360281177142082403054312614308710654946422135944003207829975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-300892478360281177142082403054312614308710654946422135944003207829975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297427426253564888157557451269602101837745104082397756990756814404157133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH3)) = N3.frac (297427426253564888157557451269602101837745104082397756990756814404157133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297427426253564888157557451269602101837745104082397756990756814404157133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297427426253564888157557451269602101837745104082397756990756814404157133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH3)) = q11EdgeS003G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 2 3 q11EdgeS003G027082E0AtanH3 q11EdgeS003G027082E0AtanH2 q11EdgeS003G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91e8f7f34262cc57 : q11EdgeS003G027082E0AtanH1 = N3.frac (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanH1_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 1 5 = q11EdgeS003G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH1 = N3.frac (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_91e8f7f34262cc57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH2 = N3.frac (297427426253564888157557451269602101837745104082397756990756814404157133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_896e78f63e19b3e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535306572462293172025 : Int) * (297427426253564888157557451269602101837745104082397756990756814404157133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-31842971220815458277835549848541868212471390198861962974975300410266332750372017472219960865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH2) = N3.frac (-31842971220815458277835549848541868212471390198861962974975300410266332750372017472219960865) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-31842971220815458277835549848541868212471390198861962974975300410266332750372017472219960865 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH2)) = N3.frac (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH2)) = q11EdgeS003G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 1 4 q11EdgeS003G027082E0AtanH2 q11EdgeS003G027082E0AtanH1 q11EdgeS003G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94fec8ad405b6fba : q11EdgeS003G027082E0AtanH0 = N3.frac (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanH0_exact : hsum (-q11EdgeS003G027082E0AtanDown ^ 2) 0 6 = q11EdgeS003G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge8 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (-535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E0AtanH0 = N3.frac (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_94fec8ad405b6fba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E0AtanH1 = N3.frac (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_91e8f7f34262cc57
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535306572462293172025 : Int) * (7497041997311445116570339714512519815033755792790438419376199800403526951174920448581616740831 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-4013215855186654227459158434227153868921619589591413152551682296524946856461776386959158794553886556553605324452775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH1) = N3.frac (-4013215855186654227459158434227153868921619589591413152551682296524946856461776386959158794553886556553605324452775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-4013215855186654227459158434227153868921619589591413152551682296524946856461776386959158794553886556553605324452775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH1)) = N3.frac (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082E0AtanDown ^ 2)) * q11EdgeS003G027082E0AtanH1)) = q11EdgeS003G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E0AtanDown ^ 2) 0 5 q11EdgeS003G027082E0AtanH1 q11EdgeS003G027082E0AtanH0 q11EdgeS003G027082E0AtanH1_exact hBridge33
theorem q11EdgeS003G027082E0AtanP0_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_edd2048991048b5b : q11EdgeS003G027082E0AtanP1 = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP1_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP1 = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_edd2048991048b5b
  have hBridge2 : q11EdgeS003G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP0 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535306572462293172025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (535306572462293172025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP0 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 0 q11EdgeS003G027082E0AtanP0 q11EdgeS003G027082E0AtanP1 q11EdgeS003G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4dd79c4a7db1dc2 : q11EdgeS003G027082E0AtanP2 = N3.frac (286553126521328330565133073500936242600625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP2_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP2 = N3.frac (286553126521328330565133073500936242600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f4dd79c4a7db1dc2
  have hBridge2 : q11EdgeS003G027082E0AtanP1 = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_edd2048991048b5b
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535306572462293172025 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (286553126521328330565133073500936242600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP1 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (286553126521328330565133073500936242600625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286553126521328330565133073500936242600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (286553126521328330565133073500936242600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP1 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 1 q11EdgeS003G027082E0AtanP1 q11EdgeS003G027082E0AtanP2 q11EdgeS003G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f37ab9235f5001b5 : q11EdgeS003G027082E0AtanP3 = N3.frac (153393771986486107334530236053063348232086221206627866497515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP3_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP3 = N3.frac (153393771986486107334530236053063348232086221206627866497515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f37ab9235f5001b5
  have hBridge2 : q11EdgeS003G027082E0AtanP2 = N3.frac (286553126521328330565133073500936242600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f4dd79c4a7db1dc2
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286553126521328330565133073500936242600625 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (153393771986486107334530236053063348232086221206627866497515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP2 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (153393771986486107334530236053063348232086221206627866497515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153393771986486107334530236053063348232086221206627866497515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (153393771986486107334530236053063348232086221206627866497515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP2 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 2 q11EdgeS003G027082E0AtanP2 q11EdgeS003G027082E0AtanP3 q11EdgeS003G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5cf6d144e2949f9 : q11EdgeS003G027082E0AtanP4 = N3.frac (82112694319148401863383685885190751679203006955031981979366555092082225063250390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP4_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP4 = N3.frac (82112694319148401863383685885190751679203006955031981979366555092082225063250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b5cf6d144e2949f9
  have hBridge2 : q11EdgeS003G027082E0AtanP3 = N3.frac (153393771986486107334530236053063348232086221206627866497515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f37ab9235f5001b5
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153393771986486107334530236053063348232086221206627866497515625 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (82112694319148401863383685885190751679203006955031981979366555092082225063250390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP3 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (82112694319148401863383685885190751679203006955031981979366555092082225063250390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82112694319148401863383685885190751679203006955031981979366555092082225063250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (82112694319148401863383685885190751679203006955031981979366555092082225063250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP3 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 3 q11EdgeS003G027082E0AtanP3 q11EdgeS003G027082E0AtanP4 q11EdgeS003G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7e2c642c7bd6ae80 : q11EdgeS003G027082E0AtanP5 = N3.frac (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP5_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP5 = N3.frac (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7e2c642c7bd6ae80
  have hBridge2 : q11EdgeS003G027082E0AtanP4 = N3.frac (82112694319148401863383685885190751679203006955031981979366555092082225063250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b5cf6d144e2949f9
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82112694319148401863383685885190751679203006955031981979366555092082225063250390625 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP4 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP4 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 4 q11EdgeS003G027082E0AtanP4 q11EdgeS003G027082E0AtanP5 q11EdgeS003G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2d1cd475a8c79e3 : q11EdgeS003G027082E0AtanP6 = N3.frac (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanP6_exact : (q11EdgeS003G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G027082E0AtanP6 = N3.frac (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b2d1cd475a8c79e3
  have hBridge2 : q11EdgeS003G027082E0AtanP5 = N3.frac (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7e2c642c7bd6ae80
  have hBridge3 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23136693205 : Int) * (-23136693205 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (535306572462293172025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E0AtanDown ^ 2) = (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanDown) := pow_two q11EdgeS003G027082E0AtanDown
  have hBridge10 : (q11EdgeS003G027082E0AtanDown ^ 2) = N3.frac (535306572462293172025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43955464951627342881084645606059311694998457911163181732900356822355683094456657569739666838851572265625 : Int) * (535306572462293172025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E0AtanP5 * (q11EdgeS003G027082E0AtanDown ^ 2)) = N3.frac (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E0AtanP5 * (q11EdgeS003G027082E0AtanDown ^ 2)) = q11EdgeS003G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E0AtanDown ^ 2) 5 q11EdgeS003G027082E0AtanP5 q11EdgeS003G027082E0AtanP6 q11EdgeS003G027082E0AtanP5_exact hBridge19
def q11EdgeS003G027082E0AtanSeries : QI := ⟨((-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545 : Rat) / (9009 * 2 ^ 494)), ((-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G027082E0AtanShifted : QI := ⟨((35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G027082E0AtanPositive : QI := ⟨((309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G027082E0AtanValue : QI := ⟨((387520269651 : Rat) / 274877906944), ((775040539303 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c88322700818f44f : q11EdgeS003G027082E0AtanSeries.lo = N3.frac (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e3c0f351e1056f4 : q11EdgeS003G027082E0AtanSeries.hi = N3.frac (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanSeries_exact : atser q11EdgeS003G027082E0AtanRatio = q11EdgeS003G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082E0AtanRatio q11EdgeS003G027082E0AtanDown q11EdgeS003G027082E0AtanUp q11EdgeS003G027082E0AtanH0 q11EdgeS003G027082E0AtanP6 q11EdgeS003G027082E0AtanSeries
    q11EdgeS003G027082E0AtanDown_exact q11EdgeS003G027082E0AtanUp_exact q11EdgeS003G027082E0AtanH0_exact q11EdgeS003G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0AtanDown = N3.frac (-23136693205) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G027082E0AtanUp = N3.frac (-92546772819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082E0AtanH0 = N3.frac (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_94fec8ad405b6fba
  have hBridge7 : q11EdgeS003G027082E0AtanP6 = N3.frac (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b2d1cd475a8c79e3
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23136693205 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23136693204 rfl
  have hBridge11 : q11EdgeS003G027082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-23136693205 : Int) * (1702586177526149226654376765903243119063594587562443245652958775774867877371511158219921248370149022135883469505711193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-39392214044496180522150323803183440760301674856930758154896957095615504228154215474968531842800744205288689655584612867775543565 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) = N3.frac (-39392214044496180522150323803183440760301674856930758154896957095615504228154215474968531842800744205288689655584612867775543565) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082E0AtanDown) = N3.frac (23136693205) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23136693205) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23136693205 : Int) * (23529649284242090059463542807433395761877271813480059781286992568846075940673103736757227909721889802721390038334297119140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) = N3.frac (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat)) = N3.frac (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-39392214044496180522150323803183440760301674856930758154896957095615504228154215474968531842800744205288689655584612867775543565 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) - (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat))) = N3.frac (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-39392214044496180522150323803183440760301674856930758154896957095615504228154215474968531842800744205288689655584612867775543565 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (544398276710757078653788196817970871213901672810882126544696547122506499907485382352491063713498801238382775408083821674871973876953125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-38693090028268802066099986865084315928599952288472166171723231319605120657051862908544906472027376345920771304982857155908062864513298833317475666062295 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) + (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat))) = N3.frac (-38693090028268802066099986865084315928599952288472166171723231319605120657051862908544906472027376345920771304982857155908062864513298833317475666062295) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-92546772819 : Int) * 274877906944 - (-23136693205 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G027082E0AtanUp - q11EdgeS003G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-38693090028268802066099986865084315928599952288472166171723231319605120657051862908544906472027376345920771304982857155908062864513298833317475666062295 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) + (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G027082E0AtanUp - q11EdgeS003G027082E0AtanDown)) = N3.frac (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082E0AtanSeries.lo = N3.frac (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c88322700818f44f
  have hBridge53 : q11EdgeS003G027082E0AtanSeries.hi = N3.frac (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e3c0f351e1056f4
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) - (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat))) = q11EdgeS003G027082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082E0AtanDown * q11EdgeS003G027082E0AtanH0) + (((-q11EdgeS003G027082E0AtanDown) * q11EdgeS003G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G027082E0AtanUp - q11EdgeS003G027082E0AtanDown)) = q11EdgeS003G027082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e4507d25c782520a : q11EdgeS003G027082E0AtanShifted.lo = N3.frac (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_327b33f3ca6fb7a0 : q11EdgeS003G027082E0AtanShifted.hi = N3.frac (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanShifted_exact : atanS q11EdgeS003G027082E0AtanReduced = q11EdgeS003G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082E0AtanReduced q11EdgeS003G027082E0AtanRatio q11EdgeS003G027082E0AtanIndex q11EdgeS003G027082E0AtanSeries q11EdgeS003G027082E0AtanShifted
    q11EdgeS003G027082E0AtanIndex_exact q11EdgeS003G027082E0AtanRatio_exact q11EdgeS003G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082E0AtanSeries.lo = N3.frac (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c88322700818f44f
  have hBridge9 : q11EdgeS003G027082E0AtanSeries.hi = N3.frac (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e3c0f351e1056f4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-38693090028269556602111507974395330079040741996099668639441747202232511606466174702553778246767316898535078214321373554434778468690140205873269123093545 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082E0AtanSeries.lo) = N3.frac (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-38693090027849724301800523026558949004743118186072681050543580221680260163969086630361635950987654414664432363406094944250408336705093186848855542164439 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082E0AtanSeries.hi) = N3.frac (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082E0AtanShifted.lo = N3.frac (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4507d25c782520a
  have hBridge21 : q11EdgeS003G027082E0AtanShifted.hi = N3.frac (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_327b33f3ca6fb7a0
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082E0AtanSeries.lo) = q11EdgeS003G027082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082E0AtanSeries.hi) = q11EdgeS003G027082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3fb87bfce51a3587 : q11EdgeS003G027082E0AtanPositive.lo = N3.frac (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4bafae993867548 : q11EdgeS003G027082E0AtanPositive.hi = N3.frac (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E0AtanPositive_exact : atanP q11EdgeS003G027082E0AtanMagnitude = q11EdgeS003G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082E0AtanMagnitude q11EdgeS003G027082E0AtanReduced q11EdgeS003G027082E0AtanShifted q11EdgeS003G027082E0AtanPositive
    q11EdgeS003G027082E0AtanReduced_exact q11EdgeS003G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0AtanMagnitude = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (300255116080108729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251490195830108728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082E0AtanShifted.lo = N3.frac (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4507d25c782520a
  have hBridge24 : q11EdgeS003G027082E0AtanShifted.hi = N3.frac (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_327b33f3ca6fb7a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (35375782333631944619858243892316849238537539161078938120018713419631793592679840174684312448099413594465565157657896158758993816444333438188012447328599153086851655997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082E0AtanShifted.hi) = N3.frac (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (35375782333431752978416637991831027626589633324085728942657864760794802746755793684412526252511913967757474144657691207030527926143661781929559423090947424903560746691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082E0AtanShifted.lo) = N3.frac (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082E0AtanPositive.lo = N3.frac (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fb87bfce51a3587
  have hBridge46 : q11EdgeS003G027082E0AtanPositive.hi = N3.frac (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4bafae993867548
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082E0AtanShifted.hi) = q11EdgeS003G027082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082E0AtanShifted.lo) = q11EdgeS003G027082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082E0AtanValue_exact : atanI q11EdgeS003G027082E0AtanArgument = q11EdgeS003G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082E0AtanArgument q11EdgeS003G027082E0AtanMagnitude q11EdgeS003G027082E0AtanPositive q11EdgeS003G027082E0AtanValue
    q11EdgeS003G027082E0AtanMagnitude_exact q11EdgeS003G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0AtanArgument = N3.frac (300255116080108729) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (300255116080108729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300255116080108729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082E0AtanPositive.lo = N3.frac (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fb87bfce51a3587
  have hBridge10 : q11EdgeS003G027082E0AtanPositive.hi = N3.frac (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4bafae993867548
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1550081078604 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43955182861268328732002426900036702036017267321934215451506917060112086692074050764192320838797834371551040602479558944870069321272389176460120366517645503177601056768 rfl
  have hInt13 : (309755569889235319680323750365034883863805436186140865181789261256748023448846919280051889727814149053334237056217354276268921653257732974485934350200486485190156277443 : Int) * 1099511627776 < ((1550081078604 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175762260027768968240785146875015135842803987891102699377322341137270522644076484170681411055725596629846465823088818130638452654467518341699006161482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G027082E0AtanPositive.lo) = N3.frac (1550081078604) 1099511627776 := root129_rdn_cert (1550081078604 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1550081078606 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44350778728749891062395415587210933192335829791601964010492670305404699200248625856102459283960772985421987874087187773166618505784791399999693447581535917718963748863 rfl
  have hInt17 : (309755569889435511322863943479965891960617279892009333548544216191650198868915112061310588970082401354716696728690176383004375075686246516121929984316837750964242819389 : Int) * 1099511627776 ≤ (1550081078606 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175366664160287405910392158187840904686485425421434950818336587891977910135901909078771272610562658015975518551481189302341903469955116118159433080418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G027082E0AtanPositive.hi) = N3.frac (1550081078606) 1099511627776 := root129_rup_cert (1550081078606 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082E0AtanValue.lo = N3.frac (387520269651) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G027082E0AtanValue.hi = N3.frac (775040539303) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1550081078604 : Int) * 274877906944 = (387520269651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082E0AtanPositive.lo) = q11EdgeS003G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1550081078606 : Int) * 549755813888 = (775040539303 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082E0AtanPositive.hi) = q11EdgeS003G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082E0 : EV := ⟨⟨((230208124825 : Rat) / 1099511627776), ((57552031431 : Rat) / 274877906944)⟩, ⟨((1892760807927 : Rat) / 2199023255552), ((236595101087 : Rat) / 274877906944)⟩, ⟨((387520269651 : Rat) / 274877906944), ((775040539303 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G027082E0AtU_exact : edge q11EdgeS003G027082E0U q11EdgeS003G027082Y = q11EdgeS003G027082E0 := by
  refine q11Edge082_exact q11EdgeS003G027082E0U q11EdgeS003G027082Y q11EdgeS003G027082E0LogArgument q11EdgeS003G027082E0AtanArgument q11EdgeS003G027082E0LogValue q11EdgeS003G027082E0AtanValue q11EdgeS003G027082E0
    q11EdgeS003G027082E0LogArgument_exact q11EdgeS003G027082E0AtanArgument_exact q11EdgeS003G027082E0LogValue_exact q11EdgeS003G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E0U = N3.frac (300255116080108729) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (300255116080108729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300255116080108729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082E0LogValue.lo = N3.frac (1892760807927) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082E0LogValue.hi = N3.frac (236595101087) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1892760807927 : Int) * (2199023255552 : Int) = (1892760807927 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) = N3.frac (1892760807927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (236595101087 : Int) * (274877906944 : Int) = (236595101087 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) = N3.frac (236595101087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082E0AtanValue.lo = N3.frac (387520269651) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G027082E0AtanValue.hi = N3.frac (775040539303) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1892760807927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-306262447625 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-306262447625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2262842824735341567205703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (300255116080108729 : Int) * (-306262447625 : Int) * (2262842824735341567205703680 : Int) = (-735654934100980759357342549 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-735654934100980759357342549) (2262842824735341567205703680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (387520269651 : Int) * (441961489206121399844864 : Int) = (236217438059868879159375 : Int) * 25725544500521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.lo) = N3.frac (236217438059868879159375) (441961489206121399844864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2262842824735341567205703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2262842824735341567205703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-735654934100980759357342549 : Int) * 441961489206121399844864 + (236217438059868879159375 : Int) * 2262842824735341567205703680) * (2262842824735341567205703680 : Int) = (473778348765547901938657451 : Int) * 2262842824735341567205703680 * 441961489206121399844864 := rfl
  have hBridge57 : ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.lo)) = N3.frac (473778348765547901938657451) (2262842824735341567205703680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((236595101087 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-38282805857 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-38282805857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (300255116080108729 : Int) * (-38282805857 : Int) * (35356919136489711987589120000 : Int) = (-11494608316465801331758025753 : Int) * 128627722502605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-11494608316465801331758025753) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (775040539303 : Int) * (883922978412242799689728 : Int) = (472434876120347319821875 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.hi) = N3.frac (472434876120347319821875) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11494608316465801331758025753 : Int) * 883922978412242799689728 + (472434876120347319821875 : Int) * 35356919136489711987589120000) * (35356919136489711987589120000 : Int) = (7402786728348091461116974247 : Int) * 35356919136489711987589120000 * 883922978412242799689728 := rfl
  have hBridge77 : ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.hi)) = N3.frac (7402786728348091461116974247) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2262842824735341567205703680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (230208124825 : Int) * 2262842824735341567205703680 ≤ (473778348765547901938657451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203904756773120831679102976 rfl
  have hInt80 : (473778348765547901938657451 : Int) * 1099511627776 < ((230208124825 : Int)+1) * 2262842824735341567205703680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058938067962220735526600703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.lo))) = N3.frac (230208124825) 1099511627776 := root129_rdn_cert (230208124825 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35356919136489711987589120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((230208125724 : Int)-1) * 35356919136489711987589120000 < (7402786728348091461116974247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13611351820674212835908124671 rfl
  have hInt84 : (7402786728348091461116974247 : Int) * 1099511627776 ≤ (230208125724 : Int) * 35356919136489711987589120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21745567315815499151680995328 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.hi))) = N3.frac (230208125724) 1099511627776 := root129_rup_cert (230208125724 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082E0.g.lo = N3.frac (230208124825) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (230208124825 : Int) * 1099511627776 = (230208124825 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.lo))) = q11EdgeS003G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082E0.g.hi = N3.frac (57552031431) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (230208125724 : Int) * 274877906944 = (57552031431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E0AtanValue.hi))) = q11EdgeS003G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082E0.l.lo = N3.frac (1892760807927) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1892760807927 : Int) * 2199023255552 = (1892760807927 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.lo) = q11EdgeS003G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082E0.l.hi = N3.frac (236595101087) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (236595101087 : Int) * 274877906944 = (236595101087 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E0LogValue.hi) = q11EdgeS003G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082E0.a.lo = N3.frac (387520269651) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (387520269651 : Int) * 274877906944 = (387520269651 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G027082E0AtanValue.lo = q11EdgeS003G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082E0.a.hi = N3.frac (775040539303) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (775040539303 : Int) * 549755813888 = (775040539303 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G027082E0AtanValue.hi = q11EdgeS003G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082E0_exact : edge (q11EdgeS003G027082X) q11EdgeS003G027082Y = q11EdgeS003G027082E0 := by
  rw [q11EdgeS003G027082E0U_exact]
  exact q11EdgeS003G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
