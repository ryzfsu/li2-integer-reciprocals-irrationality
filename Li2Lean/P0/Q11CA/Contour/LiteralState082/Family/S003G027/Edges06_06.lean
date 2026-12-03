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
def q11EdgeS003G027082P06U : Rat := ((171627393577503729 : Rat) / 128627722502605000)
def q11EdgeS003G027082P06LogArgument : Rat := ((31833979673196228308107551008905441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082P06AtanArgument : Rat := ((171627393577503729 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082P06U_exact : q11EdgeS003G027082X - pinnedEdge 6 = q11EdgeS003G027082P06U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (32 : Int) * 128627722502605000) * (128627722502605000 : Int) = (171627393577503729 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 6) = N3.frac (171627393577503729) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P06U = N3.frac (171627393577503729) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (171627393577503729 : Int) * 128627722502605000 = (171627393577503729 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 6) = q11EdgeS003G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P06LogArgument_exact : q11EdgeS003G027082P06U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P06LogArgument := by
  have hBridge1 : q11EdgeS003G027082P06U = N3.frac (171627393577503729) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171627393577503729 : Int) * (171627393577503729 : Int) * (16545090996207156684231786025000000 : Int) = (29455962226207368245607551008905441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082P06U * q11EdgeS003G027082P06U) = N3.frac (29455962226207368245607551008905441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06U ^ 2) = (q11EdgeS003G027082P06U * q11EdgeS003G027082P06U) := pow_two q11EdgeS003G027082P06U
  have hBridge8 : (q11EdgeS003G027082P06U ^ 2) = N3.frac (29455962226207368245607551008905441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((29455962226207368245607551008905441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P06U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P06LogArgument = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 = (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P06U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P06AtanArgument_exact : q11EdgeS003G027082P06U / q11EdgeS003G027082Y = q11EdgeS003G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P06U = N3.frac (171627393577503729) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171627393577503729 : Int) * 25725544500521 * (48764920250000000 : Int) = (171627393577503729 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P06U / q11EdgeS003G027082Y) = N3.frac (171627393577503729) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P06AtanArgument = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (171627393577503729 : Int) * 48764920250000000 = (171627393577503729 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P06U / q11EdgeS003G027082Y) = q11EdgeS003G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P06LogK : Int := 1
def q11EdgeS003G027082P06LogDown : Rat := ((1057770876481 : Rat) / 1099511627776)
def q11EdgeS003G027082P06LogUp : Rat := ((528885438241 : Rat) / 549755813888)
def q11EdgeS003G027082P06LogY : Rat := ((-41740751295 : Rat) / 2157282504257)
theorem q11EdgeS003G027082P06LogK_exact : logRed q11EdgeS003G027082P06LogArgument = q11EdgeS003G027082P06LogK := by
  have hBridge1 : q11EdgeS003G027082P06LogArgument = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7947932472463933730540947748064161 : Int) * 31833979673196228308107551008905441 + (-15292410348807076631923138684374370 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P06LogArgument.num = (31833979673196228308107551008905441 : Int) ∧ q11EdgeS003G027082P06LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (7947932472463933730540947748064161) (-15292410348807076631923138684374370) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 114 ≤ 31833979673196228308107551008905441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31833979673196228308107551008905441 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31833979673196228308107551008905441 = 114 := N3.log2 hInt5 hInt6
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
  have hInt21 : (31833979673196228308107551008905441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P06LogArgument / pow2z (1 : Int)) = N3.frac (31833979673196228308107551008905441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (31833979673196228308107551008905441 : Int) * 3 ≤ (4 : Int) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36858788950068568549531635173283677 rfl
  have hBridge42 : (q11EdgeS003G027082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33090181992414313368463572050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33090181992414313368463572049999999 rfl
  have hInt45 : (2 : Int) * 33090181992414313368463572050000000 ≤ (31833979673196228308107551008905441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29321575034760058187395508926716323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (114 : Int) - 113 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31833979673196228308107551008905441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G027082P06LogDown_exact : rdn (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK) = q11EdgeS003G027082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogArgument = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33090181992414313368463572050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31833979673196228308107551008905441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK) = N3.frac (31833979673196228308107551008905441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33090181992414313368463572050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1057770876481 : Int) * 33090181992414313368463572050000000 ≤ (31833979673196228308107551008905441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32190358661555756229978549923129216 rfl
  have hInt18 : (31833979673196228308107551008905441 : Int) * 1099511627776 < ((1057770876481 : Int)+1) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899823330858557138485022126870783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK)) = N3.frac (1057770876481) 1099511627776 := root129_rdn_cert (1057770876481 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P06LogDown = N3.frac (1057770876481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057770876481 : Int) * 1099511627776 = (1057770876481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK)) = q11EdgeS003G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P06LogUp_exact : rup (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK) = q11EdgeS003G027082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogArgument = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33090181992414313368463572050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31833979673196228308107551008905441 : Int) * 1 * (33090181992414313368463572050000000 : Int) = (31833979673196228308107551008905441 : Int) * 16545090996207156684231786025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK) = N3.frac (31833979673196228308107551008905441) (33090181992414313368463572050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33090181992414313368463572050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1057770876482 : Int)-1) * 33090181992414313368463572050000000 < (31833979673196228308107551008905441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32190358661555756229978549923129215 rfl
  have hInt18 : (31833979673196228308107551008905441 : Int) * 1099511627776 ≤ (1057770876482 : Int) * 33090181992414313368463572050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899823330858557138485022126870784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK)) = N3.frac (1057770876482) 1099511627776 := root129_rup_cert (1057770876482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P06LogUp = N3.frac (528885438241) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057770876482 : Int) * 549755813888 = (528885438241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P06LogArgument / pow2z q11EdgeS003G027082P06LogK)) = q11EdgeS003G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P06LogY_exact : logCoordinate q11EdgeS003G027082P06LogDown = q11EdgeS003G027082P06LogY := by
  have hBridge1 : q11EdgeS003G027082P06LogDown = N3.frac (1057770876481) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1057770876481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-41740751295 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P06LogDown - (1 : Rat)) = N3.frac (-41740751295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1057770876481 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2157282504257 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P06LogDown + (1 : Rat)) = N3.frac (2157282504257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-41740751295 : Int) * 1099511627776 * (2157282504257 : Int) = (-41740751295 : Int) * 1099511627776 * (2157282504257 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P06LogDown - (1 : Rat)) / (q11EdgeS003G027082P06LogDown + (1 : Rat))) = N3.frac (-41740751295) (2157282504257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P06LogDown = ((q11EdgeS003G027082P06LogDown - (1 : Rat)) / (q11EdgeS003G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P06LogDown = N3.frac (-41740751295) (2157282504257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt23 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-41740751295 : Int) * 2157282504257 = (-41740751295 : Int) * 2157282504257 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P06LogDown = q11EdgeS003G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P06LogH0 : Rat := ((168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148 : Rat) / 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173)
def q11EdgeS003G027082P06LogH1 : Rat := ((36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997 : Rat) / 108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031)
def q11EdgeS003G027082P06LogH2 : Rat := ((7763347142099161367511529407236327658601829596476141974416227902503191114848 : Rat) / 38806355461271014574371540149004209238984690036843287592410830503446915204865)
def q11EdgeS003G027082P06LogH3 : Rat := ((238312733843575290468689639599417779260817006470711 : Rat) / 1667703385764845103774946716172649261611291746796877)
def q11EdgeS003G027082P06LogH4 : Rat := ((51208226447774924851935764 : Rat) / 460732912514161969089082851)
def q11EdgeS003G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P06LogP1 : Rat := ((1742290318671044177025 : Rat) / 4653867803173353223122049)
def q11EdgeS003G027082P06LogP2 : Rat := ((3035575554534848669612171375419159537850625 : Rat) / 21658485529413572776298009300943496904042749958401)
def q11EdgeS003G027082P06LogP3 : Rat := ((5288853900260553130450512534532360521035910694242901990506890625 : Rat) / 100795728470833804089276727659751192828531662433359188551716442866095883649)
def q11EdgeS003G027082P06LogP4 : Rat := ((9214718947289554009414323275547824044711017291961209370572708019889899532044812890625 : Rat) / 469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801)
def q11EdgeS003G027082P06LogP5 : Rat := ((16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625 : Rat) / 2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249)
def q11EdgeS003G027082P06LogP6 : Rat := ((27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625 : Rat) / 10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201)
theorem q11EdgeS003G027082P06LogH6_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 6 0 = q11EdgeS003G027082P06LogH6 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P06LogH5_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 5 1 = q11EdgeS003G027082P06LogH5 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4653867803173353223122049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH6)) = q11EdgeS003G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 5 0 q11EdgeS003G027082P06LogH6 q11EdgeS003G027082P06LogH5 q11EdgeS003G027082P06LogH6_exact hBridge32
theorem q11EdgeS003G027082P06LogH4_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 4 2 = q11EdgeS003G027082P06LogH4 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH4 = N3.frac (51208226447774924851935764) (460732912514161969089082851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51192545834906885454342539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (1 : Int) * (51192545834906885454342539 : Int) = (1742290318671044177025 : Int) * 4653867803173353223122049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH5) = N3.frac (1742290318671044177025) (51192545834906885454342539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51192545834906885454342539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (460732912514161969089082851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51192545834906885454342539 + (1742290318671044177025 : Int) * 9) * (460732912514161969089082851 : Int) = (51208226447774924851935764 : Int) * 9 * 51192545834906885454342539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH5)) = N3.frac (51208226447774924851935764) (460732912514161969089082851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460732912514161969089082851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (460732912514161969089082851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51208226447774924851935764 : Int) * 460732912514161969089082851 = (51208226447774924851935764 : Int) * 460732912514161969089082851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH5)) = q11EdgeS003G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 4 1 q11EdgeS003G027082P06LogH5 q11EdgeS003G027082P06LogH4 q11EdgeS003G027082P06LogH5_exact hBridge32
theorem q11EdgeS003G027082P06LogH3_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 3 3 = q11EdgeS003G027082P06LogH3 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH3 = N3.frac (238312733843575290468689639599417779260817006470711) (1667703385764845103774946716172649261611291746796877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH4 = N3.frac (51208226447774924851935764) (460732912514161969089082851) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (460732912514161969089082851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238243340823549300539278102310378465944470249542411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (51208226447774924851935764 : Int) * (238243340823549300539278102310378465944470249542411 : Int) = (9913288575141418487362469862759045192393846900 : Int) * 4653867803173353223122049 * 460732912514161969089082851 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH4) = N3.frac (9913288575141418487362469862759045192393846900) (238243340823549300539278102310378465944470249542411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238243340823549300539278102310378465944470249542411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1667703385764845103774946716172649261611291746796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238243340823549300539278102310378465944470249542411 + (9913288575141418487362469862759045192393846900 : Int) * 7) * (1667703385764845103774946716172649261611291746796877 : Int) = (238312733843575290468689639599417779260817006470711 : Int) * 7 * 238243340823549300539278102310378465944470249542411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH4)) = N3.frac (238312733843575290468689639599417779260817006470711) (1667703385764845103774946716172649261611291746796877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1667703385764845103774946716172649261611291746796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1667703385764845103774946716172649261611291746796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238312733843575290468689639599417779260817006470711 : Int) * 1667703385764845103774946716172649261611291746796877 = (238312733843575290468689639599417779260817006470711 : Int) * 1667703385764845103774946716172649261611291746796877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH4)) = q11EdgeS003G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 3 2 q11EdgeS003G027082P06LogH4 q11EdgeS003G027082P06LogH3 q11EdgeS003G027082P06LogH4_exact hBridge32
theorem q11EdgeS003G027082P06LogH2_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 2 4 = q11EdgeS003G027082P06LogH2 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH2 = N3.frac (7763347142099161367511529407236327658601829596476141974416227902503191114848) (38806355461271014574371540149004209238984690036843287592410830503446915204865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH3 = N3.frac (238312733843575290468689639599417779260817006470711) (1667703385764845103774946716172649261611291746796877) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1667703385764845103774946716172649261611291746796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7761271092254202914874308029800841847796938007368657518482166100689383040973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (238312733843575290468689639599417779260817006470711 : Int) * (7761271092254202914874308029800841847796938007368657518482166100689383040973 : Int) = (415209968991690527444275487097162160978317821496891186812360362761614775 : Int) * 4653867803173353223122049 * 1667703385764845103774946716172649261611291746796877 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH3) = N3.frac (415209968991690527444275487097162160978317821496891186812360362761614775) (7761271092254202914874308029800841847796938007368657518482166100689383040973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7761271092254202914874308029800841847796938007368657518482166100689383040973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38806355461271014574371540149004209238984690036843287592410830503446915204865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7761271092254202914874308029800841847796938007368657518482166100689383040973 + (415209968991690527444275487097162160978317821496891186812360362761614775 : Int) * 5) * (38806355461271014574371540149004209238984690036843287592410830503446915204865 : Int) = (7763347142099161367511529407236327658601829596476141974416227902503191114848 : Int) * 5 * 7761271092254202914874308029800841847796938007368657518482166100689383040973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH3)) = N3.frac (7763347142099161367511529407236327658601829596476141974416227902503191114848) (38806355461271014574371540149004209238984690036843287592410830503446915204865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38806355461271014574371540149004209238984690036843287592410830503446915204865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38806355461271014574371540149004209238984690036843287592410830503446915204865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7763347142099161367511529407236327658601829596476141974416227902503191114848 : Int) * 38806355461271014574371540149004209238984690036843287592410830503446915204865 = (7763347142099161367511529407236327658601829596476141974416227902503191114848 : Int) * 38806355461271014574371540149004209238984690036843287592410830503446915204865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH3)) = q11EdgeS003G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 2 3 q11EdgeS003G027082P06LogH3 q11EdgeS003G027082P06LogH2 q11EdgeS003G027082P06LogH3_exact hBridge32
theorem q11EdgeS003G027082P06LogH1_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 1 5 = q11EdgeS003G027082P06LogH1 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH1 = N3.frac (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997) (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH2 = N3.frac (7763347142099161367511529407236327658601829596476141974416227902503191114848) (38806355461271014574371540149004209238984690036843287592410830503446915204865) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38806355461271014574371540149004209238984690036843287592410830503446915204865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (7763347142099161367511529407236327658601829596476141974416227902503191114848 : Int) * (36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677 : Int) = (2705200913232377588092858982080916128147112939275187796749083621576390820228678452152693683593440 : Int) * 4653867803173353223122049 * 38806355461271014574371540149004209238984690036843287592410830503446915204865 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH2) = N3.frac (2705200913232377588092858982080916128147112939275187796749083621576390820228678452152693683593440) (36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677 + (2705200913232377588092858982080916128147112939275187796749083621576390820228678452152693683593440 : Int) * 3) * (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 : Int) = (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997 : Int) * 3 * 36119929647941918996328543717922491526175446677638009576388353262569778681367551454776249116746713677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH2)) = N3.frac (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997) (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997 : Int) * 108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 = (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997 : Int) * 108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH2)) = q11EdgeS003G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 1 4 q11EdgeS003G027082P06LogH2 q11EdgeS003G027082P06LogH1 q11EdgeS003G027082P06LogH2_exact hBridge32
theorem q11EdgeS003G027082P06LogH0_exact : hsum (q11EdgeS003G027082P06LogY ^ 2) 0 6 = q11EdgeS003G027082P06LogH0 := by
  have hBridge1 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt2 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge6 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge8 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P06LogH0 = N3.frac (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148) (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P06LogH1 = N3.frac (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997) (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031) := rfl
  have hInt19 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1742290318671044177025 : Int) * (36128045250681616129092822294868734274559888016455835139778600513434507853828237490132707197797493997 : Int) * (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) = (20981847824257325691692222441096131968058402757970225562239732628926192927687933064356968302707946258405844765941414272975 : Int) * 4653867803173353223122049 * 108359788943825756988985631153767474578526340032914028729165059787709336044102654364328747350240141031 := rfl
  have hBridge23 : ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH1) = N3.frac (20981847824257325691692222441096131968058402757970225562239732628926192927687933064356968302707946258405844765941414272975) (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 + (20981847824257325691692222441096131968058402757970225562239732628926192927687933064356968302707946258405844765941414272975 : Int) * 1) * (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) = (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148 : Int) * 1 * 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH1)) = N3.frac (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148) (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148 : Int) * 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 = (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148 : Int) * 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P06LogY ^ 2) * q11EdgeS003G027082P06LogH1)) = q11EdgeS003G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 0 5 q11EdgeS003G027082P06LogH1 q11EdgeS003G027082P06LogH0 q11EdgeS003G027082P06LogH1_exact hBridge32
theorem q11EdgeS003G027082P06LogP0_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P06LogP0 := by
  have hBridge1 : q11EdgeS003G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P06LogP1_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P06LogP1 := by
  have hBridge1 : q11EdgeS003G027082P06LogP1 = N3.frac (1742290318671044177025) (4653867803173353223122049) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1742290318671044177025 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 1 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP0 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1742290318671044177025 : Int) * 4653867803173353223122049 = (1742290318671044177025 : Int) * 4653867803173353223122049 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP0 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 0 q11EdgeS003G027082P06LogP0 q11EdgeS003G027082P06LogP1 q11EdgeS003G027082P06LogP0_exact hBridge19
theorem q11EdgeS003G027082P06LogP2_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P06LogP2 := by
  have hBridge1 : q11EdgeS003G027082P06LogP2 = N3.frac (3035575554534848669612171375419159537850625) (21658485529413572776298009300943496904042749958401) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP1 = N3.frac (1742290318671044177025) (4653867803173353223122049) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21658485529413572776298009300943496904042749958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1742290318671044177025 : Int) * (1742290318671044177025 : Int) * (21658485529413572776298009300943496904042749958401 : Int) = (3035575554534848669612171375419159537850625 : Int) * 4653867803173353223122049 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP1 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (3035575554534848669612171375419159537850625) (21658485529413572776298009300943496904042749958401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21658485529413572776298009300943496904042749958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21658485529413572776298009300943496904042749958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035575554534848669612171375419159537850625 : Int) * 21658485529413572776298009300943496904042749958401 = (3035575554534848669612171375419159537850625 : Int) * 21658485529413572776298009300943496904042749958401 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP1 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 1 q11EdgeS003G027082P06LogP1 q11EdgeS003G027082P06LogP2 q11EdgeS003G027082P06LogP1_exact hBridge19
theorem q11EdgeS003G027082P06LogP3_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P06LogP3 := by
  have hBridge1 : q11EdgeS003G027082P06LogP3 = N3.frac (5288853900260553130450512534532360521035910694242901990506890625) (100795728470833804089276727659751192828531662433359188551716442866095883649) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP2 = N3.frac (3035575554534848669612171375419159537850625) (21658485529413572776298009300943496904042749958401) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (21658485529413572776298009300943496904042749958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100795728470833804089276727659751192828531662433359188551716442866095883649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035575554534848669612171375419159537850625 : Int) * (1742290318671044177025 : Int) * (100795728470833804089276727659751192828531662433359188551716442866095883649 : Int) = (5288853900260553130450512534532360521035910694242901990506890625 : Int) * 21658485529413572776298009300943496904042749958401 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP2 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (5288853900260553130450512534532360521035910694242901990506890625) (100795728470833804089276727659751192828531662433359188551716442866095883649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100795728470833804089276727659751192828531662433359188551716442866095883649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100795728470833804089276727659751192828531662433359188551716442866095883649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5288853900260553130450512534532360521035910694242901990506890625 : Int) * 100795728470833804089276727659751192828531662433359188551716442866095883649 = (5288853900260553130450512534532360521035910694242901990506890625 : Int) * 100795728470833804089276727659751192828531662433359188551716442866095883649 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP2 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 2 q11EdgeS003G027082P06LogP2 q11EdgeS003G027082P06LogP3 q11EdgeS003G027082P06LogP2_exact hBridge19
theorem q11EdgeS003G027082P06LogP4_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P06LogP4 := by
  have hBridge1 : q11EdgeS003G027082P06LogP4 = N3.frac (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625) (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP3 = N3.frac (5288853900260553130450512534532360521035910694242901990506890625) (100795728470833804089276727659751192828531662433359188551716442866095883649) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (100795728470833804089276727659751192828531662433359188551716442866095883649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5288853900260553130450512534532360521035910694242901990506890625 : Int) * (1742290318671044177025 : Int) * (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 : Int) = (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625 : Int) * 100795728470833804089276727659751192828531662433359188551716442866095883649 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP3 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625) (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625 : Int) * 469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 = (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625 : Int) * 469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP3 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 3 q11EdgeS003G027082P06LogP3 q11EdgeS003G027082P06LogP4 q11EdgeS003G027082P06LogP3_exact hBridge19
theorem q11EdgeS003G027082P06LogP5_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P06LogP5 := by
  have hBridge1 : q11EdgeS003G027082P06LogP5 = N3.frac (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625) (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP4 = N3.frac (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625) (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9214718947289554009414323275547824044711017291961209370572708019889899532044812890625 : Int) * (1742290318671044177025 : Int) * (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 : Int) = (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625 : Int) * 469089995427817129822448619713279110729551255553740384108939652760646476381396772139951287230476801 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP4 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625) (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625 : Int) * 2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 = (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625 : Int) * 2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP4 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 4 q11EdgeS003G027082P06LogP4 q11EdgeS003G027082P06LogP5 q11EdgeS003G027082P06LogP4_exact hBridge19
theorem q11EdgeS003G027082P06LogP6_exact : (q11EdgeS003G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P06LogP6 := by
  have hBridge1 : q11EdgeS003G027082P06LogP6 = N3.frac (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625) (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201) := rfl
  have hBridge2 : q11EdgeS003G027082P06LogP5 = N3.frac (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625) (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249) := rfl
  have hBridge3 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hInt4 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge8 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge10 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge9.trans hBridge8
  have hInt11 : (2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16054715611137225785641249418135743643754896427827205720554357188394804486807043204048474550359564462890625 : Int) * (1742290318671044177025 : Int) * (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 : Int) = (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625 : Int) * 2183082826512253613694284066066721283833628730190704903504815640932393833955453275954339355118451281859649014935272086085249 * 4653867803173353223122049 := rfl
  have hBridge15 : (q11EdgeS003G027082P06LogP5 * (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625) (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625 : Int) * 10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 = (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625 : Int) * 10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 := rfl
  have hBridge19 : (q11EdgeS003G027082P06LogP5 * (q11EdgeS003G027082P06LogY ^ 2)) = q11EdgeS003G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06LogY ^ 2) 5 q11EdgeS003G027082P06LogP5 q11EdgeS003G027082P06LogP6 q11EdgeS003G027082P06LogP5_exact hBridge19
def q11EdgeS003G027082P06LogPositive : QI := ⟨((89946211331 : Rat) / 137438953472), ((359784845325 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082P06LogPositive_exact : logPos q11EdgeS003G027082P06LogArgument q11EdgeS003G027082P06LogK = q11EdgeS003G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P06LogArgument q11EdgeS003G027082P06LogK q11EdgeS003G027082P06LogDown q11EdgeS003G027082P06LogUp q11EdgeS003G027082P06LogY q11EdgeS003G027082P06LogH0 q11EdgeS003G027082P06LogP6 q11EdgeS003G027082P06LogPositive
    q11EdgeS003G027082P06LogDown_exact q11EdgeS003G027082P06LogUp_exact q11EdgeS003G027082P06LogY_exact q11EdgeS003G027082P06LogH0_exact q11EdgeS003G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06LogDown = N3.frac (1057770876481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P06LogUp = N3.frac (528885438241) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082P06LogY = N3.frac (-41740751295) (2157282504257) := rfl
  have hBridge7 : q11EdgeS003G027082P06LogH0 = N3.frac (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148) (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173) := rfl
  have hBridge8 : q11EdgeS003G027082P06LogP6 = N3.frac (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625) (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1057770876481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057770876480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2157282504257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157282504256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-41740751295 : Int) * 1 < (0 : Int) * 2157282504257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41740751294 rfl
  have hBridge16 : q11EdgeS003G027082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082P06LogY) = N3.frac (41740751295) (2157282504257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41740751295) (2157282504257))
  have hInt18 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-41740751295 : Int) * (168118359489267785580151565309578634987157470627442247795433044084423251407497590181548487312423456649451379994781892042837148 : Int) * (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) = (-7017386631564929859556493775992071484244525500461334467204932729952681920515615610079849306891330467728964050556729353529604880855106660 : Int) * 2157282504257 * 168097377641443528254459873087137538855189412224684277569870804351794325214569902248484130344120748703192974150015950628564173 := rfl
  have hBridge22 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0) = N3.frac (-7017386631564929859556493775992071484244525500461334467204932729952681920515615610079849306891330467728964050556729353529604880855106660) (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7017386631564929859556493775992071484244525500461334467204932729952681920515615610079849306891330467728964050556729353529604880855106660 : Int) * (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) = (-14034773263129859719112987551984142968489051000922668934409865459905363841031231220159698613782660935457928101113458707059209761710213320 : Int) * 1 * 362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) = N3.frac (-14034773263129859719112987551984142968489051000922668934409865459905363841031231220159698613782660935457928101113458707059209761710213320) (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21917513220555987581097026770603092834335825620581531800296980796094135871617961278825345647970059844888699128175739192409056830357945526965698178820214910990657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41740751295 : Int) * (27971975578301264880348691884308281037929857414456005558141489693708740565131154566256565388595200335243897083306625605712890625 : Int) * (21917513220555987581097026770603092834335825620581531800296980796094135871617961278825345647970059844888699128175739192409056830357945526965698178820214910990657 : Int) = (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 2157282504257 * 10159778877966056322060520589024134153436133899664930202429850019341585693705312577616436421774565916793174755919632341364277489466593389742145555201 := rfl
  have hBridge32 : ((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) = N3.frac (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375) (21917513220555987581097026770603092834335825620581531800296980796094135871617961278825345647970059844888699128175739192409056830357945526965698178820214910990657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2157282504257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-41740751295 : Int) * (-41740751295 : Int) * (4653867803173353223122049 : Int) = (1742290318671044177025 : Int) * 2157282504257 * 2157282504257 := rfl
  have hBridge37 : (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) = N3.frac (1742290318671044177025) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082P06LogY ^ 2) = (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogY) := pow_two q11EdgeS003G027082P06LogY
  have hBridge39 : (q11EdgeS003G027082P06LogY ^ 2) = N3.frac (1742290318671044177025) (4653867803173353223122049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4653867803173353223122049 - (1742290318671044177025 : Int) * 1) * (4653867803173353223122049 : Int) = (4652125512854682178945024 : Int) * 1 * 4653867803173353223122049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2)) = N3.frac (4652125512854682178945024) (4653867803173353223122049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21917513220555987581097026770603092834335825620581531800296980796094135871617961278825345647970059844888699128175739192409056830357945526965698178820214910990657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4653867803173353223122049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21909307858326428588750286455144758201069835126957135363796252664942914411962267793804701124054460633713742371520252038495142944577579280850956936412523850104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4652125512854682178945024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 4653867803173353223122049 * (21909307858326428588750286455144758201069835126957135363796252664942914411962267793804701124054460633713742371520252038495142944577579280850956936412523850104832 : Int) = (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 21917513220555987581097026770603092834335825620581531800296980796094135871617961278825345647970059844888699128175739192409056830357945526965698178820214910990657 * (4652125512854682178945024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))) = N3.frac (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375) (21909307858326428588750286455144758201069835126957135363796252664942914411962267793804701124054460633713742371520252038495142944577579280850956936412523850104832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21909307858326428588750286455144758201069835126957135363796252664942914411962267793804701124054460633713742371520252038495142944577579280850956936412523850104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * (10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 : Int) = (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 1 * 21909307858326428588750286455144758201069835126957135363796252664942914411962267793804701124054460633713742371520252038495142944577579280850956936412523850104832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2)))) = N3.frac (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375) (10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G027082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G027082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((528885438241 : Int) * 1099511627776 - (1057770876481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1057770876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1057770876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1057770876481 : Int) = (1 : Int) * 1099511627776 * (1057770876481 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) / q11EdgeS003G027082P06LogDown) = N3.frac (1) (1057770876481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14034773263129859719112987551984142968489051000922668934409865459905363841031231220159698613782660935457928101113458707059209761710213320 : Int) * 10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 - (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461) * (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) = (-2967796671115326361908076479426626112970547947682084745929440244209198769675247918631192573098302208754515014610582057477547557723818813026322029447304888971065 : Int) * 362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 * 10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) = N3.frac (-2967796671115326361908076479426626112970547947682084745929440244209198769675247918631192573098302208754515014610582057477547557723818813026322029447304888971065) (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2967796671115326361908076479426626112970547947682084745929440244209198769675247918631192573098302208754515014610582057477547557723818813026322029447304888971065 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) * (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Int) = (23929841863608615618092928909442802383267120974256675942020646664936109368228085219821259918090954721282482805959337376792797944380568180145549139016726913327834716945222848627 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogK : Rat) * L2.lo)) = N3.frac (23929841863608615618092928909442802383267120974256675942020646664936109368228085219821259918090954721282482805959337376792797944380568180145549139016726913327834716945222848627) (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14034773263129859719112987551984142968489051000922668934409865459905363841031231220159698613782660935457928101113458707059209761710213320 : Int) * 10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 + (1167571275843686895954552680821496871913194639991619865721521583725902266096817271806318895046257286624116131320877755633740498753662109375 : Int) * 362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461) * (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) = (-2967796671115326361891730481564814496427184210150583789722655519249316091555146616459029941372946766949226550079934455464809931885326524447449662464753619439815 : Int) * 362633531797367934861226930942338467397314656084138787867105783103989755510288837585789539790887611939217924486274275968483392365670184461 * 10954653929163214294375143227572379100534917563478567681898126332471457205981133896902350562027230316856871185760126019247571472288789640425478468206261925052416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) = N3.frac (-2967796671115326361891730481564814496427184210150583789722655519249316091555146616459029941372946766949226550079934455464809931885326524447449662464753619439815) (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1057770876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2967796671115326361891730481564814496427184210150583789722655519249316091555146616459029941372946766949226550079934455464809931885326524447449662464753619439815 : Int) * 1057770876481 + (1 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) * (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) = (-2967796671042831855558515231919059012880104335626226963605867690037886811783028257557003405858424158414384229924450289624028172296289612881267750476051021041863 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 * 1057770876481 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) / q11EdgeS003G027082P06LogDown)) = N3.frac (-2967796671042831855558515231919059012880104335626226963605867690037886811783028257557003405858424158414384229924450289624028172296289612881267750476051021041863) (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2967796671042831855558515231919059012880104335626226963605867690037886811783028257557003405858424158414384229924450289624028172296289612881267750476051021041863 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912) * (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Int) = (23929841863643183692522557198194266082679976892496681643098735891237141401988874397430460094178213054306721029330996836894649161520694447712128614074936997962701597971225653133 : Int) * 76682577504142500060626002593006653703744422944349973773286884327300200441867937278316453934190612217998098300320882134733000306021527482978349277443833475366912 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) / q11EdgeS003G027082P06LogDown)) + ((q11EdgeS003G027082P06LogK : Rat) * L2.hi)) = N3.frac (23929841863643183692522557198194266082679976892496681643098735891237141401988874397430460094178213054306721029330996836894649161520694447712128614074936997962701597971225653133) (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (719569690648 : Int) * 36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 ≤ (23929841863608615618092928909442802383267120974256675942020646664936109368228085219821259918090954721282482805959337376792797944380568180145549139016726913327834716945222848627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20989230434126930130594725098549928646665095160884928171464565673184168507540390035845256686300358921891274882925534566340536572201736372225589666758908869926184520940416663552 rfl
  have hInt115 : (23929841863608615618092928909442802383267120974256675942020646664936109368228085219821259918090954721282482805959337376792797944380568180145549139016726913327834716945222848627 : Int) * 1099511627776 < ((719569690648 : Int)+1) * 36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15575871906639261380857951003614651557223045967821991390535176990819299262973114602023840991975041343801482866784969076091199566152339766737322548208739386073815479059583336447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogK : Rat) * L2.lo))) = N3.frac (719569690648) 1099511627776 := root129_rdn_cert (719569690648 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((719569690650 : Int)-1) * 36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 < (23929841863643183692522557198194266082679976892496681643098735891237141401988874397430460094178213054306721029330996836894649161520694447712128614074936997962701597971225653133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22432127878563261146881251840389334567800791468067971907480985838225796412482943001103399364525424497970097136150789432615864372152773310986839961652471575898657086073584222207 rfl
  have hInt119 : (23929841863643183692522557198194266082679976892496681643098735891237141401988874397430460094178213054306721029330996836894649161520694447712128614074936997962701597971225653133 : Int) * 1099511627776 ≤ (719569690650 : Int) * 36565102340766191511452676102164580203888141128706919561999742664003467770513504637869097678275400265692757749710503642431736138354076138962912214967648256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14132974462202930364571424261775245636087349660638947654518756825777671358030561636765698313749975767722660613559714209815871766201302827976072253315176680101342913926415777792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) / q11EdgeS003G027082P06LogDown)) + ((q11EdgeS003G027082P06LogK : Rat) * L2.hi))) = N3.frac (719569690650) 1099511627776 := root129_rup_cert (719569690650 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082P06LogPositive.lo = N3.frac (89946211331) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G027082P06LogPositive.hi = N3.frac (359784845325) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (719569690648 : Int) * 137438953472 = (89946211331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogK : Rat) * L2.lo))) = q11EdgeS003G027082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (719569690650 : Int) * 549755813888 = (359784845325 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082P06LogY * q11EdgeS003G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P06LogY) * q11EdgeS003G027082P06LogP6) / ((1 : Rat) - (q11EdgeS003G027082P06LogY ^ 2))))) + ((q11EdgeS003G027082P06LogUp - q11EdgeS003G027082P06LogDown) / q11EdgeS003G027082P06LogDown)) + ((q11EdgeS003G027082P06LogK : Rat) * L2.hi))) = q11EdgeS003G027082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082P06LogValue : QI := ⟨((89946211331 : Rat) / 137438953472), ((359784845325 : Rat) / 549755813888)⟩
theorem q11EdgeS003G027082P06LogValue_exact : logI q11EdgeS003G027082P06LogArgument = q11EdgeS003G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P06LogArgument q11EdgeS003G027082P06LogK q11EdgeS003G027082P06LogPositive q11EdgeS003G027082P06LogValue q11EdgeS003G027082P06LogK_exact q11EdgeS003G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06LogArgument = N3.frac (31833979673196228308107551008905441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (31833979673196228308107551008905441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31833979673196228308107551008905440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P06LogPositive.lo = N3.frac (89946211331) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G027082P06LogPositive.hi = N3.frac (359784845325) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G027082P06LogValue.lo = N3.frac (89946211331) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G027082P06LogValue.hi = N3.frac (359784845325) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89946211331 : Int) * 137438953472 = (89946211331 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G027082P06LogPositive.lo = q11EdgeS003G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (359784845325 : Int) * 549755813888 = (359784845325 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G027082P06LogPositive.hi = q11EdgeS003G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P06AtanMagnitude : Rat := ((171627393577503729 : Rat) / 48764920250000000)
def q11EdgeS003G027082P06AtanReduced : Rat := ((48764920250000000 : Rat) / 171627393577503729)
def q11EdgeS003G027082P06AtanRatio : Rat := ((23432287422496271 : Rat) / 735274494560014916)
def q11EdgeS003G027082P06AtanDown : Rat := ((35040073709 : Rat) / 1099511627776)
def q11EdgeS003G027082P06AtanUp : Rat := ((17520036855 : Rat) / 549755813888)
def q11EdgeS003G027082P06AtanIndex : Nat := 1
theorem q11EdgeS003G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P06AtanArgument = q11EdgeS003G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P06AtanArgument = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (171627393577503729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171627393577503729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P06AtanMagnitude = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (171627393577503729 : Int) * 48764920250000000 = (171627393577503729 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082P06AtanArgument = q11EdgeS003G027082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P06AtanMagnitude = q11EdgeS003G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P06AtanMagnitude = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (171627393577503729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122862473327503728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (171627393577503729 : Int) = (48764920250000000 : Int) * 1 * (171627393577503729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P06AtanMagnitude) = N3.frac (48764920250000000) (171627393577503729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P06AtanReduced = N3.frac (48764920250000000) (171627393577503729) := rfl
  have hInt14 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 171627393577503729 = (48764920250000000 : Int) * 171627393577503729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P06AtanMagnitude) = q11EdgeS003G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P06AtanIndex_exact : atIdx q11EdgeS003G027082P06AtanReduced = q11EdgeS003G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P06AtanReduced = N3.frac (48764920250000000) (171627393577503729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (171627393577503729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171627393577503728 rfl
  have hInt12 : (1 : Int) * 171627393577503729 ≤ (48764920250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218491968422496271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (171627393577503729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171627393577503728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48764920250000000 : Int) * 8 < (3 : Int) * 171627393577503729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124762818732511186 rfl
  have hBridge25 : q11EdgeS003G027082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P06AtanIndex]
theorem q11EdgeS003G027082P06AtanRatio_exact : (q11EdgeS003G027082P06AtanReduced - (q11EdgeS003G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P06AtanReduced * ((q11EdgeS003G027082P06AtanIndex : Rat) / 4)) = q11EdgeS003G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P06AtanReduced = N3.frac (48764920250000000) (171627393577503729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (686509574310014916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 4 - (1 : Int) * 171627393577503729) * (686509574310014916 : Int) = (23432287422496271 : Int) * 171627393577503729 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P06AtanReduced - ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (23432287422496271) (686509574310014916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (1 : Int) * (171627393577503729 : Int) = (12191230062500000 : Int) * 171627393577503729 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P06AtanReduced * ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (12191230062500000) (171627393577503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 171627393577503729 + (12191230062500000 : Int) * 1) * (171627393577503729 : Int) = (183818623640003729 : Int) * 1 * 171627393577503729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P06AtanReduced * ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (183818623640003729) (171627393577503729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (686509574310014916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171627393577503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (735274494560014916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183818623640003729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23432287422496271 : Int) * 171627393577503729 * (735274494560014916 : Int) = (23432287422496271 : Int) * 686509574310014916 * (183818623640003729 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P06AtanReduced - ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P06AtanReduced * ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23432287422496271) (735274494560014916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P06AtanRatio = N3.frac (23432287422496271) (735274494560014916) := rfl
  have hInt35 : (735274494560014916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (735274494560014916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23432287422496271 : Int) * 735274494560014916 = (23432287422496271 : Int) * 735274494560014916 := rfl
  have hBridge38 : ((q11EdgeS003G027082P06AtanReduced - ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P06AtanReduced * ((q11EdgeS003G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P06AtanDown_exact : rdn q11EdgeS003G027082P06AtanRatio = q11EdgeS003G027082P06AtanDown := by
  have hBridge1 : q11EdgeS003G027082P06AtanRatio = N3.frac (23432287422496271) (735274494560014916) := rfl
  have hInt2 : 0 < (735274494560014916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35040073709 : Int) * 735274494560014916 ≤ (23432287422496271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693324187720579852 rfl
  have hInt4 : (23432287422496271 : Int) * 1099511627776 < ((35040073709 : Int)+1) * 735274494560014916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41950306839435063 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P06AtanRatio) = N3.frac (35040073709) 1099511627776 := root129_rdn_cert (35040073709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35040073709 : Int) * 1099511627776 = (35040073709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P06AtanRatio) = q11EdgeS003G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P06AtanUp_exact : rup q11EdgeS003G027082P06AtanRatio = q11EdgeS003G027082P06AtanUp := by
  have hBridge1 : q11EdgeS003G027082P06AtanRatio = N3.frac (23432287422496271) (735274494560014916) := rfl
  have hInt2 : 0 < (735274494560014916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35040073710 : Int)-1) * 735274494560014916 < (23432287422496271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693324187720579851 rfl
  have hInt4 : (23432287422496271 : Int) * 1099511627776 ≤ (35040073710 : Int) * 735274494560014916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41950306839435064 rfl
  have hBridge5 : (rup q11EdgeS003G027082P06AtanRatio) = N3.frac (35040073710) 1099511627776 := root129_rup_cert (35040073710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P06AtanUp = N3.frac (17520036855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35040073710 : Int) * 549755813888 = (17520036855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P06AtanRatio) = q11EdgeS003G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P06AtanH0 : Rat := ((8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G027082P06AtanH1 : Rat := ((2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G027082P06AtanH2 : Rat := ((1223537468367126577869570329779937857334301014624107754002800827846983854493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G027082P06AtanH3 : Rat := ((144574463866728058994894101631484490044927637284655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G027082P06AtanH4 : Rat := ((13287133754871131544617807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P06AtanP1 : Rat := ((1227806765532153016681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082P06AtanP2 : Rat := ((1507509453486527373075366127092688664255761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082P06AtanP3 : Rat := ((1850930306094436848367594580469191344912974962806000591883349241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082P06AtanP4 : Rat := ((2272584752351248437345453120808071633763865774184886099183817276496811186852021689121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082P06AtanP5 : Rat := ((2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082P06AtanP6 : Rat := ((3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082P06AtanH6_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 6 0 = q11EdgeS003G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P06AtanH5_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 5 1 = q11EdgeS003G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1227806765532153016681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH6)) = q11EdgeS003G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 5 0 q11EdgeS003G027082P06AtanH6 q11EdgeS003G027082P06AtanH5 q11EdgeS003G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8f21dd0f1e05abc : q11EdgeS003G027082P06AtanH4 = N3.frac (13287133754871131544617807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanH4_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 4 2 = q11EdgeS003G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH4 = N3.frac (13287133754871131544617807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8f21dd0f1e05abc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1227806765532153016681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1227806765532153016681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH5) = N3.frac (-1227806765532153016681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1227806765532153016681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287133754871131544617807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH5)) = N3.frac (13287133754871131544617807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287133754871131544617807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287133754871131544617807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH5)) = q11EdgeS003G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 4 1 q11EdgeS003G027082P06AtanH5 q11EdgeS003G027082P06AtanH4 q11EdgeS003G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16d2ce3635e98345 : q11EdgeS003G027082P06AtanH3 = N3.frac (144574463866728058994894101631484490044927637284655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanH3_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 3 3 = q11EdgeS003G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH3 = N3.frac (144574463866728058994894101631484490044927637284655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16d2ce3635e98345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH4 = N3.frac (13287133754871131544617807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8f21dd0f1e05abc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1227806765532153016681 : Int) * (13287133754871131544617807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16314032718761415324385258203932700144240638567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH4) = N3.frac (-16314032718761415324385258203932700144240638567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16314032718761415324385258203932700144240638567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144574463866728058994894101631484490044927637284655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH4)) = N3.frac (144574463866728058994894101631484490044927637284655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144574463866728058994894101631484490044927637284655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144574463866728058994894101631484490044927637284655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH4)) = q11EdgeS003G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 3 2 q11EdgeS003G027082P06AtanH4 q11EdgeS003G027082P06AtanH3 q11EdgeS003G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2ee5328b80926aa : q11EdgeS003G027082P06AtanH2 = N3.frac (1223537468367126577869570329779937857334301014624107754002800827846983854493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanH2_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 2 4 = q11EdgeS003G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH2 = N3.frac (1223537468367126577869570329779937857334301014624107754002800827846983854493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2ee5328b80926aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH3 = N3.frac (144574463866728058994894101631484490044927637284655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16d2ce3635e98345
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1227806765532153016681 : Int) * (144574463866728058994894101631484490044927637284655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-177509504858752506330967646980934826829065182139236795094453929760330055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH3) = N3.frac (-177509504858752506330967646980934826829065182139236795094453929760330055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-177509504858752506330967646980934826829065182139236795094453929760330055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223537468367126577869570329779937857334301014624107754002800827846983854493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH3)) = N3.frac (1223537468367126577869570329779937857334301014624107754002800827846983854493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223537468367126577869570329779937857334301014624107754002800827846983854493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223537468367126577869570329779937857334301014624107754002800827846983854493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH3)) = q11EdgeS003G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 2 3 q11EdgeS003G027082P06AtanH3 q11EdgeS003G027082P06AtanH2 q11EdgeS003G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_08d5ba5b01e229b5 : q11EdgeS003G027082P06AtanH1 = N3.frac (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanH1_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 1 5 = q11EdgeS003G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH1 = N3.frac (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08d5ba5b01e229b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH2 = N3.frac (1223537468367126577869570329779937857334301014624107754002800827846983854493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2ee5328b80926aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1227806765532153016681 : Int) * (1223537468367126577869570329779937857334301014624107754002800827846983854493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1502267581543240670733357758172152567660345593955007118482332723938721074854257653580551105797733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH2) = N3.frac (-1502267581543240670733357758172152567660345593955007118482332723938721074854257653580551105797733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1502267581543240670733357758172152567660345593955007118482332723938721074854257653580551105797733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH2)) = N3.frac (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH2)) = q11EdgeS003G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 1 4 q11EdgeS003G027082P06AtanH2 q11EdgeS003G027082P06AtanH1 q11EdgeS003G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25907567b2e522c3 : q11EdgeS003G027082P06AtanH0 = N3.frac (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanH0_exact : hsum (-q11EdgeS003G027082P06AtanDown ^ 2) 0 6 = q11EdgeS003G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge8 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (-1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P06AtanH0 = N3.frac (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25907567b2e522c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P06AtanH1 = N3.frac (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08d5ba5b01e229b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1227806765532153016681 : Int) * (2465562758907107904495516712867660539798463377727978942170350724310725062201785577622940659305947547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3027234636230267751693315906259945820680483518359980021200545183624553576764143833537950723766168563941666497861202031507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH1) = N3.frac (-3027234636230267751693315906259945820680483518359980021200545183624553576764143833537950723766168563941666497861202031507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3027234636230267751693315906259945820680483518359980021200545183624553576764143833537950723766168563941666497861202031507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH1)) = N3.frac (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P06AtanDown ^ 2)) * q11EdgeS003G027082P06AtanH1)) = q11EdgeS003G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P06AtanDown ^ 2) 0 5 q11EdgeS003G027082P06AtanH1 q11EdgeS003G027082P06AtanH0 q11EdgeS003G027082P06AtanH1_exact hBridge33
theorem q11EdgeS003G027082P06AtanP0_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bfaa81bd17d97c4 : q11EdgeS003G027082P06AtanP1 = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP1_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP1 = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bfaa81bd17d97c4
  have hBridge2 : q11EdgeS003G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP0 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1227806765532153016681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1227806765532153016681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP0 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 0 q11EdgeS003G027082P06AtanP0 q11EdgeS003G027082P06AtanP1 q11EdgeS003G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3320330a8725947 : q11EdgeS003G027082P06AtanP2 = N3.frac (1507509453486527373075366127092688664255761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP2_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP2 = N3.frac (1507509453486527373075366127092688664255761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3320330a8725947
  have hBridge2 : q11EdgeS003G027082P06AtanP1 = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bfaa81bd17d97c4
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1227806765532153016681 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1507509453486527373075366127092688664255761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP1 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (1507509453486527373075366127092688664255761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1507509453486527373075366127092688664255761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1507509453486527373075366127092688664255761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP1 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 1 q11EdgeS003G027082P06AtanP1 q11EdgeS003G027082P06AtanP2 q11EdgeS003G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a5e20cebdc40b4c4 : q11EdgeS003G027082P06AtanP3 = N3.frac (1850930306094436848367594580469191344912974962806000591883349241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP3_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP3 = N3.frac (1850930306094436848367594580469191344912974962806000591883349241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5e20cebdc40b4c4
  have hBridge2 : q11EdgeS003G027082P06AtanP2 = N3.frac (1507509453486527373075366127092688664255761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3320330a8725947
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1507509453486527373075366127092688664255761 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1850930306094436848367594580469191344912974962806000591883349241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP2 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (1850930306094436848367594580469191344912974962806000591883349241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1850930306094436848367594580469191344912974962806000591883349241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1850930306094436848367594580469191344912974962806000591883349241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP2 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 2 q11EdgeS003G027082P06AtanP2 q11EdgeS003G027082P06AtanP3 q11EdgeS003G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60a451113043ee4c : q11EdgeS003G027082P06AtanP4 = N3.frac (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP4_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP4 = N3.frac (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60a451113043ee4c
  have hBridge2 : q11EdgeS003G027082P06AtanP3 = N3.frac (1850930306094436848367594580469191344912974962806000591883349241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5e20cebdc40b4c4
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1850930306094436848367594580469191344912974962806000591883349241 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP3 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP3 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 3 q11EdgeS003G027082P06AtanP3 q11EdgeS003G027082P06AtanP4 q11EdgeS003G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d72e2a70e198e735 : q11EdgeS003G027082P06AtanP5 = N3.frac (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP5_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP5 = N3.frac (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d72e2a70e198e735
  have hBridge2 : q11EdgeS003G027082P06AtanP4 = N3.frac (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60a451113043ee4c
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2272584752351248437345453120808071633763865774184886099183817276496811186852021689121 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP4 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP4 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 4 q11EdgeS003G027082P06AtanP4 q11EdgeS003G027082P06AtanP5 q11EdgeS003G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a968cbefd16dabf3 : q11EdgeS003G027082P06AtanP6 = N3.frac (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanP6_exact : (q11EdgeS003G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P06AtanP6 = N3.frac (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a968cbefd16dabf3
  have hBridge2 : q11EdgeS003G027082P06AtanP5 = N3.frac (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d72e2a70e198e735
  have hBridge3 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35040073709 : Int) * (35040073709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1227806765532153016681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P06AtanDown ^ 2) = (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanDown) := pow_two q11EdgeS003G027082P06AtanDown
  have hBridge10 : (q11EdgeS003G027082P06AtanDown ^ 2) = N3.frac (1227806765532153016681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2790294934182075319195386147368382716496758062417950899477206502123711211769454836589662009374381309227401 : Int) * (1227806765532153016681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P06AtanP5 * (q11EdgeS003G027082P06AtanDown ^ 2)) = N3.frac (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P06AtanP5 * (q11EdgeS003G027082P06AtanDown ^ 2)) = q11EdgeS003G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P06AtanDown ^ 2) 5 q11EdgeS003G027082P06AtanP5 q11EdgeS003G027082P06AtanP6 q11EdgeS003G027082P06AtanP5_exact hBridge19
def q11EdgeS003G027082P06AtanSeries : QI := ⟨((4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451 : Rat) / (45045 * 2 ^ 520)), ((4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G027082P06AtanShifted : QI := ⟨((4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P06AtanPositive : QI := ⟨((19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P06AtanValue : QI := ⟨((1422723719023 : Rat) / 1099511627776), ((1422723719025 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_702cb7ddd6d44c29 : q11EdgeS003G027082P06AtanSeries.lo = N3.frac (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd55071d134426a5 : q11EdgeS003G027082P06AtanSeries.hi = N3.frac (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanSeries_exact : atser q11EdgeS003G027082P06AtanRatio = q11EdgeS003G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P06AtanRatio q11EdgeS003G027082P06AtanDown q11EdgeS003G027082P06AtanUp q11EdgeS003G027082P06AtanH0 q11EdgeS003G027082P06AtanP6 q11EdgeS003G027082P06AtanSeries
    q11EdgeS003G027082P06AtanDown_exact q11EdgeS003G027082P06AtanUp_exact q11EdgeS003G027082P06AtanH0_exact q11EdgeS003G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06AtanDown = N3.frac (35040073709) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P06AtanUp = N3.frac (17520036855) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082P06AtanH0 = N3.frac (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25907567b2e522c3
  have hBridge7 : q11EdgeS003G027082P06AtanP6 = N3.frac (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a968cbefd16dabf3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35040073709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35040073709 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35040073709 : Int) * (8944468592934907995406066615084176198731750088634899491937034125229719456711590595558183198391911417361462824387708862516333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (313414838784274692798162007578313665243103955424334161387280326934897706320565569222989947269777946333744319662608641336204855536389097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) = N3.frac (313414838784274692798162007578313665243103955424334161387280326934897706320565569222989947269777946333744319662608641336204855536389097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35040073709 : Int) * (3425942998018845685302333192953167970402559941588943758888270170812812318620805223129133967355333325585716986391108743575276081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) = N3.frac (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat)) = N3.frac (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((313414838784274692798162007578313665243103955424334161387280326934897706320565569222989947269777946333744319662608641336204855536389097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) - ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat))) = N3.frac (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((313414838784274692798162007578313665243103955424334161387280326934897706320565569222989947269777946333744319662608641336204855536389097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (120045295173412793784090373030756325067963630755567323890900510680786964086056208239377045841466479522787618800757800277112054068264654429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4925638781136659963606268660578243413236901616110866772371814122268065606744028579748750463651637270565457353824209808967283696142352297319961476381289832116421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) + ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat))) = N3.frac (4925638781136659963606268660578243413236901616110866772371814122268065606744028579748750463651637270565457353824209808967283696142352297319961476381289832116421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17520036855 : Int) * 1099511627776 - (35040073709 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G027082P06AtanUp - q11EdgeS003G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4925638781136659963606268660578243413236901616110866772371814122268065606744028579748750463651637270565457353824209808967283696142352297319961476381289832116421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) + ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P06AtanUp - q11EdgeS003G027082P06AtanDown)) = N3.frac (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082P06AtanSeries.lo = N3.frac (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_702cb7ddd6d44c29
  have hBridge52 : q11EdgeS003G027082P06AtanSeries.hi = N3.frac (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd55071d134426a5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) - ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat))) = q11EdgeS003G027082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanH0) + ((q11EdgeS003G027082P06AtanDown * q11EdgeS003G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P06AtanUp - q11EdgeS003G027082P06AtanDown)) = q11EdgeS003G027082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0dfc45f7c1974d2c : q11EdgeS003G027082P06AtanShifted.lo = N3.frac (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fe9291758e158a1 : q11EdgeS003G027082P06AtanShifted.hi = N3.frac (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanShifted_exact : atanS q11EdgeS003G027082P06AtanReduced = q11EdgeS003G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P06AtanReduced q11EdgeS003G027082P06AtanRatio q11EdgeS003G027082P06AtanIndex q11EdgeS003G027082P06AtanSeries q11EdgeS003G027082P06AtanShifted
    q11EdgeS003G027082P06AtanIndex_exact q11EdgeS003G027082P06AtanRatio_exact q11EdgeS003G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P06AtanSeries.lo = N3.frac (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_702cb7ddd6d44c29
  have hBridge9 : q11EdgeS003G027082P06AtanSeries.hi = N3.frac (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd55071d134426a5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4925638781136659962774354765026492752313155331007725439650826161131984052180088040730896802535267747466574426142847105874365497853100741399574941688215776923451 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P06AtanSeries.lo) = N3.frac (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4925638781277279127055252530640827460452934792353312375708157747758516331990353449723886806009956458977952349665104213079647457470677751384435017192911673094341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P06AtanSeries.hi) = N3.frac (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P06AtanShifted.lo = N3.frac (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dfc45f7c1974d2c
  have hBridge21 : q11EdgeS003G027082P06AtanShifted.hi = N3.frac (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fe9291758e158a1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P06AtanSeries.lo) = q11EdgeS003G027082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P06AtanSeries.hi) = q11EdgeS003G027082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6435c9313d35ed3f : q11EdgeS003G027082P06AtanPositive.lo = N3.frac (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4631b6f84db34499 : q11EdgeS003G027082P06AtanPositive.hi = N3.frac (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P06AtanPositive_exact : atanP q11EdgeS003G027082P06AtanMagnitude = q11EdgeS003G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P06AtanMagnitude q11EdgeS003G027082P06AtanReduced q11EdgeS003G027082P06AtanShifted q11EdgeS003G027082P06AtanPositive
    q11EdgeS003G027082P06AtanReduced_exact q11EdgeS003G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06AtanMagnitude = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (171627393577503729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122862473327503728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P06AtanShifted.lo = N3.frac (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dfc45f7c1974d2c
  have hBridge24 : q11EdgeS003G027082P06AtanShifted.hi = N3.frac (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fe9291758e158a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4081952966172372328480154295171444099668729635819761542141280634261327559645496212459673040197945439674715158238122773213182754487976165673718306564126672437148870354510660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P06AtanShifted.hi) = N3.frac (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4081952966158961839913743984787178388575672081303903054675495293025071201310340819287217939549939369692259082327950088769305126927913159727068541983004929006875108881391565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P06AtanShifted.lo) = N3.frac (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P06AtanPositive.lo = N3.frac (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6435c9313d35ed3f
  have hBridge46 : q11EdgeS003G027082P06AtanPositive.hi = N3.frac (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4631b6f84db34499
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P06AtanShifted.hi) = q11EdgeS003G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P06AtanShifted.lo) = q11EdgeS003G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P06AtanValue_exact : atanI q11EdgeS003G027082P06AtanArgument = q11EdgeS003G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P06AtanArgument q11EdgeS003G027082P06AtanMagnitude q11EdgeS003G027082P06AtanPositive q11EdgeS003G027082P06AtanValue
    q11EdgeS003G027082P06AtanMagnitude_exact q11EdgeS003G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06AtanArgument = N3.frac (171627393577503729) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (171627393577503729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171627393577503729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P06AtanPositive.lo = N3.frac (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6435c9313d35ed3f
  have hBridge10 : q11EdgeS003G027082P06AtanPositive.hi = N3.frac (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4631b6f84db34499
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1422723719023 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 931793529242952713708117603026046231621752749910066854858819366030650332448819525937742329119125584649557937719118562722028314359079520109373733498550288072957197164899991552 rfl
  have hInt13 : (19079420012288124601492814332693954357260703178112165015746501692411289594539205440148932907501941911811961667759730321197046460971755929733385465414488271706336049377635351627 : Int) * 1099511627776 < ((1422723719023 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13813194464025218339766295386333874149538111346490918489368666601558384353456037006533947801762909691236611130933475777138990817751861232899344619027793903927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P06AtanPositive.lo) = N3.frac (1422723719023) 1099511627776 := root129_rdn_cert (1422723719023 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1422723719025 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 931793729961447458026405101576260660533334946194217837071112035167681266815436921767987060784417177398683363333282786569743548098555773244910591816098957213317128443444330495 rfl
  have hInt17 : (19079420012301535090132949583044560923621132797574823105118086354129550879595498263159333181579472264456776194324313182020354933875081907379340325656164718901653402613386167221 : Int) * 1099511627776 ≤ (1422723719025 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13813194263306723595448007887783659720626529150206767507156373932421353419089419610703703070097618098487485705319311553291275584012384979763807760710245234786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G027082P06AtanPositive.hi) = N3.frac (1422723719025) 1099511627776 := root129_rup_cert (1422723719025 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P06AtanValue.lo = N3.frac (1422723719023) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082P06AtanValue.hi = N3.frac (1422723719025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1422723719023 : Int) * 1099511627776 = (1422723719023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P06AtanPositive.lo) = q11EdgeS003G027082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1422723719025 : Int) * 1099511627776 = (1422723719025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P06AtanPositive.hi) = q11EdgeS003G027082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P06 : EV := ⟨⟨((-111908945085 : Rat) / 274877906944), ((-447635780337 : Rat) / 1099511627776)⟩, ⟨((89946211331 : Rat) / 274877906944), ((359784845325 : Rat) / 1099511627776)⟩, ⟨((1422723719023 : Rat) / 1099511627776), ((1422723719025 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082P06AtU_exact : edge q11EdgeS003G027082P06U q11EdgeS003G027082Y = q11EdgeS003G027082P06 := by
  refine q11Edge082_exact q11EdgeS003G027082P06U q11EdgeS003G027082Y q11EdgeS003G027082P06LogArgument q11EdgeS003G027082P06AtanArgument q11EdgeS003G027082P06LogValue q11EdgeS003G027082P06AtanValue q11EdgeS003G027082P06
    q11EdgeS003G027082P06LogArgument_exact q11EdgeS003G027082P06AtanArgument_exact q11EdgeS003G027082P06LogValue_exact q11EdgeS003G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P06U = N3.frac (171627393577503729) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (171627393577503729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171627393577503729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P06LogValue.lo = N3.frac (89946211331) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G027082P06LogValue.hi = N3.frac (359784845325) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (89946211331 : Int) * (274877906944 : Int) = (89946211331 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) = N3.frac (89946211331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (359784845325 : Int) * (1099511627776 : Int) = (359784845325 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) = N3.frac (359784845325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P06AtanValue.lo = N3.frac (1422723719023) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082P06AtanValue.hi = N3.frac (1422723719025) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((89946211331 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-184931695613 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-184931695613) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (171627393577503729 : Int) * (-184931695613 : Int) * (35356919136489711987589120000 : Int) = (-31739344907927470735800440877 : Int) * 128627722502605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (-31739344907927470735800440877) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1422723719023 : Int) * (1767845956824485599379456 : Int) = (867237608699250036446875 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.lo) = N3.frac (867237608699250036446875) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31739344907927470735800440877 : Int) * 1767845956824485599379456 + (867237608699250036446875 : Int) * 35356919136489711987589120000) * (35356919136489711987589120000 : Int) = (-14394592733942470006862940877 : Int) * 35356919136489711987589120000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.lo)) = N3.frac (-14394592733942470006862940877) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((359784845325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-739726782451 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-739726782451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (171627393577503729 : Int) * (-739726782451 : Int) * (141427676545958847950356480000 : Int) = (-126957379631538255549624259779 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (-126957379631538255549624259779) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1422723719025 : Int) * (1767845956824485599379456 : Int) = (867237608700469159453125 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.hi) = N3.frac (867237608700469159453125) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-126957379631538255549624259779 : Int) * 1767845956824485599379456 + (867237608700469159453125 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (-57578370935500722793374259779 : Int) * 141427676545958847950356480000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.hi)) = N3.frac (-57578370935500722793374259779) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35356919136489711987589120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-447635780340 : Int) * 35356919136489711987589120000 ≤ (-14394592733942470006862940877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11183910762378111493181800448 rfl
  have hInt80 : (-14394592733942470006862940877 : Int) * 1099511627776 < ((-447635780340 : Int)+1) * 35356919136489711987589120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24173008374111600494407319551 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.lo))) = N3.frac (-447635780340) 1099511627776 := root129_rdn_cert (-447635780340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-447635780337 : Int)-1) * 141427676545958847950356480000 < (-57578370935500722793374259779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57821798525836732887514218495 rfl
  have hInt84 : (-57578370935500722793374259779 : Int) * 1099511627776 ≤ (-447635780337 : Int) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83605878020122115062842261504 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.hi))) = N3.frac (-447635780337) 1099511627776 := root129_rup_cert (-447635780337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P06.g.lo = N3.frac (-111908945085) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-447635780340 : Int) * 274877906944 = (-111908945085 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.lo))) = q11EdgeS003G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P06.g.hi = N3.frac (-447635780337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-447635780337 : Int) * 1099511627776 = (-447635780337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P06AtanValue.hi))) = q11EdgeS003G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P06.l.lo = N3.frac (89946211331) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (89946211331 : Int) * 274877906944 = (89946211331 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.lo) = q11EdgeS003G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P06.l.hi = N3.frac (359784845325) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (359784845325 : Int) * 1099511627776 = (359784845325 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P06LogValue.hi) = q11EdgeS003G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P06.a.lo = N3.frac (1422723719023) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1422723719023 : Int) * 1099511627776 = (1422723719023 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082P06AtanValue.lo = q11EdgeS003G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P06.a.hi = N3.frac (1422723719025) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1422723719025 : Int) * 1099511627776 = (1422723719025 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082P06AtanValue.hi = q11EdgeS003G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P06_exact : edge (q11EdgeS003G027082X - pinnedEdge 6) q11EdgeS003G027082Y = q11EdgeS003G027082P06 := by
  rw [q11EdgeS003G027082P06U_exact]
  exact q11EdgeS003G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
