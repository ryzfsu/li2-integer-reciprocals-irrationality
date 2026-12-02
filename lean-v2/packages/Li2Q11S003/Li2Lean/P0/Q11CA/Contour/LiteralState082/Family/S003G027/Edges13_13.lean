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
def q11EdgeS003G027082F04U : Rat := ((879079867341831229 : Rat) / 128627722502605000)
def q11EdgeS003G027082F04LogArgument : Rat := ((775159430612720451830881675119650441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082F04AtanArgument : Rat := ((879079867341831229 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082F04U_exact : q11EdgeS003G027082X + frequencyEdge 4 = q11EdgeS003G027082F04U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 2 + (9 : Int) * 128627722502605000) * (128627722502605000 : Int) = (879079867341831229 : Int) * 128627722502605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G027082X + frequencyEdge 4) = N3.frac (879079867341831229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082F04U = N3.frac (879079867341831229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (879079867341831229 : Int) * 128627722502605000 = (879079867341831229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X + frequencyEdge 4) = q11EdgeS003G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082F04LogArgument_exact : q11EdgeS003G027082F04U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082F04LogArgument := by
  have hBridge1 : q11EdgeS003G027082F04U = N3.frac (879079867341831229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (879079867341831229 : Int) * (879079867341831229 : Int) * (16545090996207156684231786025000000 : Int) = (772781413165731591768381675119650441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082F04U * q11EdgeS003G027082F04U) = N3.frac (772781413165731591768381675119650441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04U ^ 2) = (q11EdgeS003G027082F04U * q11EdgeS003G027082F04U) := pow_two q11EdgeS003G027082F04U
  have hBridge8 : (q11EdgeS003G027082F04U ^ 2) = N3.frac (772781413165731591768381675119650441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((772781413165731591768381675119650441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082F04U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082F04LogArgument = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 = (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082F04U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082F04AtanArgument_exact : q11EdgeS003G027082F04U / q11EdgeS003G027082Y = q11EdgeS003G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G027082F04U = N3.frac (879079867341831229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (879079867341831229 : Int) * 25725544500521 * (48764920250000000 : Int) = (879079867341831229 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082F04U / q11EdgeS003G027082Y) = N3.frac (879079867341831229) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082F04AtanArgument = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879079867341831229 : Int) * 48764920250000000 = (879079867341831229 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082F04U / q11EdgeS003G027082Y) = q11EdgeS003G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082F04LogK : Int := 6
def q11EdgeS003G027082F04LogDown : Rat := ((804899629607 : Rat) / 1099511627776)
def q11EdgeS003G027082F04LogUp : Rat := ((100612453701 : Rat) / 137438953472)
def q11EdgeS003G027082F04LogY : Rat := ((-294611998169 : Rat) / 1904411257383)
theorem q11EdgeS003G027082F04LogK_exact : logRed q11EdgeS003G027082F04LogArgument = q11EdgeS003G027082F04LogK := by
  have hBridge1 : q11EdgeS003G027082F04LogArgument = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2512273879589655725317774666919161 : Int) * 775159430612720451830881675119650441 + (-117703359292031585205116439449525869 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082F04LogArgument.num = (775159430612720451830881675119650441 : Int) ∧ q11EdgeS003G027082F04LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (2512273879589655725317774666919161) (-117703359292031585205116439449525869) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 775159430612720451830881675119650441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (775159430612720451830881675119650441 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 775159430612720451830881675119650441 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1058885823757258027790834305600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775159430612720451830881675119650441 : Int) * 1 * (1058885823757258027790834305600000000 : Int) = (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082F04LogArgument / pow2z (6 : Int)) = N3.frac (775159430612720451830881675119650441) (1058885823757258027790834305600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1058885823757258027790834305600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058885823757258027790834305599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (775159430612720451830881675119650441 : Int) * 3 ≤ (4 : Int) * 1058885823757258027790834305600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910065003190870755670692197041048677 rfl
  have hBridge42 : (q11EdgeS003G027082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1058885823757258027790834305600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058885823757258027790834305599999999 rfl
  have hInt45 : (2 : Int) * 1058885823757258027790834305600000000 ≤ (775159430612720451830881675119650441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207706644323645299910976414158951323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 113 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 775159430612720451830881675119650441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS003G027082F04LogDown_exact : rdn (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK) = q11EdgeS003G027082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogArgument = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1058885823757258027790834305600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (775159430612720451830881675119650441 : Int) * 1 * (1058885823757258027790834305600000000 : Int) = (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK) = N3.frac (775159430612720451830881675119650441) (1058885823757258027790834305600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058885823757258027790834305600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (804899629607 : Int) * 1058885823757258027790834305600000000 ≤ (775159430612720451830881675119650441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589521397449065029107410048826249216 rfl
  have hInt18 : (775159430612720451830881675119650441 : Int) * 1099511627776 < ((804899629607 : Int)+1) * 1058885823757258027790834305600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469364426308192998683424256773750783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK)) = N3.frac (804899629607) 1099511627776 := root129_rdn_cert (804899629607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F04LogDown = N3.frac (804899629607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (804899629607 : Int) * 1099511627776 = (804899629607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK)) = q11EdgeS003G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F04LogUp_exact : rup (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK) = q11EdgeS003G027082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogArgument = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1058885823757258027790834305600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (775159430612720451830881675119650441 : Int) * 1 * (1058885823757258027790834305600000000 : Int) = (775159430612720451830881675119650441 : Int) * 16545090996207156684231786025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK) = N3.frac (775159430612720451830881675119650441) (1058885823757258027790834305600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058885823757258027790834305600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((804899629608 : Int)-1) * 1058885823757258027790834305600000000 < (775159430612720451830881675119650441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589521397449065029107410048826249215 rfl
  have hInt18 : (775159430612720451830881675119650441 : Int) * 1099511627776 ≤ (804899629608 : Int) * 1058885823757258027790834305600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469364426308192998683424256773750784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK)) = N3.frac (804899629608) 1099511627776 := root129_rup_cert (804899629608 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F04LogUp = N3.frac (100612453701) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (804899629608 : Int) * 137438953472 = (100612453701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082F04LogArgument / pow2z q11EdgeS003G027082F04LogK)) = q11EdgeS003G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F04LogY_exact : logCoordinate q11EdgeS003G027082F04LogDown = q11EdgeS003G027082F04LogY := by
  have hBridge1 : q11EdgeS003G027082F04LogDown = N3.frac (804899629607) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((804899629607 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-294611998169 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082F04LogDown - (1 : Rat)) = N3.frac (-294611998169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((804899629607 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1904411257383 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082F04LogDown + (1 : Rat)) = N3.frac (1904411257383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-294611998169 : Int) * 1099511627776 * (1904411257383 : Int) = (-294611998169 : Int) * 1099511627776 * (1904411257383 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082F04LogDown - (1 : Rat)) / (q11EdgeS003G027082F04LogDown + (1 : Rat))) = N3.frac (-294611998169) (1904411257383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082F04LogDown = ((q11EdgeS003G027082F04LogDown - (1 : Rat)) / (q11EdgeS003G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082F04LogDown = N3.frac (-294611998169) (1904411257383) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt23 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-294611998169 : Int) * 1904411257383 = (-294611998169 : Int) * 1904411257383 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082F04LogDown = q11EdgeS003G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082F04LogH0 : Rat := ((27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812 : Rat) / 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985)
def q11EdgeS003G027082F04LogH1 : Rat := ((2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907 : Rat) / 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865)
def q11EdgeS003G027082F04LogH2 : Rat := ((415252619226993637302593512621793910210366308273045367207854460482465544032 : Rat) / 2040716425938616997147001079081615737117849116467916658916535193771843211785)
def q11EdgeS003G027082F04LogH3 : Rat := ((16381665616307240362935258763508111829428365168735 : Rat) / 112535922613739181987700803020540541990982605044613)
def q11EdgeS003G027082F04LogH4 : Rat := ((502170008332151450941588 : Rat) / 4432733845524232199121731)
def q11EdgeS003G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F04LogP1 : Rat := ((86796229465130859352561 : Rat) / 3626782237247099072008689)
def q11EdgeS003G027082F04LogP2 : Rat := ((7533585449363650383010068906989882684097258721 : Rat) / 13153549396411073219341652301102141271673291498721)
def q11EdgeS003G027082F04LogP3 : Rat := ((653886811358138376988143775795123857173848467300806726431984970934481 : Rat) / 47705059307655981751488336913596212036521148177172077740906017516744386769)
def q11EdgeS003G027082F04LogP4 : Rat := ((56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841 : Rat) / 173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841)
def q11EdgeS003G027082F04LogP5 : Rat := ((4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801 : Rat) / 627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449)
def q11EdgeS003G027082F04LogP6 : Rat := ((427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361 : Rat) / 2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361)
theorem q11EdgeS003G027082F04LogH6_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 6 0 = q11EdgeS003G027082F04LogH6 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082F04LogH5_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 5 1 = q11EdgeS003G027082F04LogH5 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3626782237247099072008689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH6)) = q11EdgeS003G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 5 0 q11EdgeS003G027082F04LogH6 q11EdgeS003G027082F04LogH5 q11EdgeS003G027082F04LogH6_exact hBridge32
theorem q11EdgeS003G027082F04LogH4_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 4 2 = q11EdgeS003G027082F04LogH4 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH4 = N3.frac (502170008332151450941588) (4432733845524232199121731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39894604609718089792095579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (1 : Int) * (39894604609718089792095579 : Int) = (86796229465130859352561 : Int) * 3626782237247099072008689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH5) = N3.frac (86796229465130859352561) (39894604609718089792095579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39894604609718089792095579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4432733845524232199121731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39894604609718089792095579 + (86796229465130859352561 : Int) * 9) * (4432733845524232199121731 : Int) = (502170008332151450941588 : Int) * 9 * 39894604609718089792095579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH5)) = N3.frac (502170008332151450941588) (4432733845524232199121731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4432733845524232199121731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4432733845524232199121731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502170008332151450941588 : Int) * 4432733845524232199121731 = (502170008332151450941588 : Int) * 4432733845524232199121731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH5)) = q11EdgeS003G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 4 1 q11EdgeS003G027082F04LogH5 q11EdgeS003G027082F04LogH4 q11EdgeS003G027082F04LogH5_exact hBridge32
theorem q11EdgeS003G027082F04LogH3_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 3 3 = q11EdgeS003G027082F04LogH3 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH3 = N3.frac (16381665616307240362935258763508111829428365168735) (112535922613739181987700803020540541990982605044613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH4 = N3.frac (502170008332151450941588) (4432733845524232199121731) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4432733845524232199121731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16076560373391311712528686145791505998711800720659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (502170008332151450941588 : Int) * (16076560373391311712528686145791505998711800720659 : Int) = (43586463273704092915224659673800832959509206868 : Int) * 3626782237247099072008689 * 4432733845524232199121731 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH4) = N3.frac (43586463273704092915224659673800832959509206868) (16076560373391311712528686145791505998711800720659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16076560373391311712528686145791505998711800720659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112535922613739181987700803020540541990982605044613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16076560373391311712528686145791505998711800720659 + (43586463273704092915224659673800832959509206868 : Int) * 7) * (112535922613739181987700803020540541990982605044613 : Int) = (16381665616307240362935258763508111829428365168735 : Int) * 7 * 16076560373391311712528686145791505998711800720659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH4)) = N3.frac (16381665616307240362935258763508111829428365168735) (112535922613739181987700803020540541990982605044613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112535922613739181987700803020540541990982605044613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112535922613739181987700803020540541990982605044613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16381665616307240362935258763508111829428365168735 : Int) * 112535922613739181987700803020540541990982605044613 = (16381665616307240362935258763508111829428365168735 : Int) * 112535922613739181987700803020540541990982605044613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH4)) = q11EdgeS003G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 3 2 q11EdgeS003G027082F04LogH4 q11EdgeS003G027082F04LogH3 q11EdgeS003G027082F04LogH4_exact hBridge32
theorem q11EdgeS003G027082F04LogH2_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 2 4 = q11EdgeS003G027082F04LogH2 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH2 = N3.frac (415252619226993637302593512621793910210366308273045367207854460482465544032) (2040716425938616997147001079081615737117849116467916658916535193771843211785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH3 = N3.frac (16381665616307240362935258763508111829428365168735) (112535922613739181987700803020540541990982605044613) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112535922613739181987700803020540541990982605044613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408143285187723399429400215816323147423569823293583331783307038754368642357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (16381665616307240362935258763508111829428365168735 : Int) * (408143285187723399429400215816323147423569823293583331783307038754368642357 : Int) = (1421866807854047574638659361094152557359296995892407084909484345619380335 : Int) * 3626782237247099072008689 * 112535922613739181987700803020540541990982605044613 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH3) = N3.frac (1421866807854047574638659361094152557359296995892407084909484345619380335) (408143285187723399429400215816323147423569823293583331783307038754368642357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408143285187723399429400215816323147423569823293583331783307038754368642357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2040716425938616997147001079081615737117849116467916658916535193771843211785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408143285187723399429400215816323147423569823293583331783307038754368642357 + (1421866807854047574638659361094152557359296995892407084909484345619380335 : Int) * 5) * (2040716425938616997147001079081615737117849116467916658916535193771843211785 : Int) = (415252619226993637302593512621793910210366308273045367207854460482465544032 : Int) * 5 * 408143285187723399429400215816323147423569823293583331783307038754368642357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH3)) = N3.frac (415252619226993637302593512621793910210366308273045367207854460482465544032) (2040716425938616997147001079081615737117849116467916658916535193771843211785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2040716425938616997147001079081615737117849116467916658916535193771843211785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2040716425938616997147001079081615737117849116467916658916535193771843211785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (415252619226993637302593512621793910210366308273045367207854460482465544032 : Int) * 2040716425938616997147001079081615737117849116467916658916535193771843211785 = (415252619226993637302593512621793910210366308273045367207854460482465544032 : Int) * 2040716425938616997147001079081615737117849116467916658916535193771843211785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH3)) = q11EdgeS003G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 2 3 q11EdgeS003G027082F04LogH3 q11EdgeS003G027082F04LogH2 q11EdgeS003G027082F04LogH3_exact hBridge32
theorem q11EdgeS003G027082F04LogH1_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 1 5 = q11EdgeS003G027082F04LogH1 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH1 = N3.frac (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907) (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH2 = N3.frac (415252619226993637302593512621793910210366308273045367207854460482465544032) (2040716425938616997147001079081615737117849116467916658916535193771843211785) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2040716425938616997147001079081615737117849116467916658916535193771843211785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (415252619226993637302593512621793910210366308273045367207854460482465544032 : Int) * (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) = (36042361624422750354312194008813481836066407247320674668939380557120454303770184703665018157465952 : Int) * 3626782237247099072008689 * 2040716425938616997147001079081615737117849116467916658916535193771843211785 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH2) = N3.frac (36042361624422750354312194008813481836066407247320674668939380557120454303770184703665018157465952) (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 + (36042361624422750354312194008813481836066407247320674668939380557120454303770184703665018157465952 : Int) * 3) * (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) = (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907 : Int) * 3 * 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH2)) = N3.frac (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907) (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907 : Int) * 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 = (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907 : Int) * 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH2)) = q11EdgeS003G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 1 4 q11EdgeS003G027082F04LogH2 q11EdgeS003G027082F04LogH1 q11EdgeS003G027082F04LogH2_exact hBridge32
theorem q11EdgeS003G027082F04LogH0_exact : hsum (q11EdgeS003G027082F04LogY ^ 2) 0 6 = q11EdgeS003G027082F04LogH0 := by
  have hBridge1 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt2 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge6 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge8 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F04LogH0 = N3.frac (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812) (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F04LogH1 = N3.frac (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907) (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865) := rfl
  have hInt19 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86796229465130859352561 : Int) * (2503120389908609854581426849147635977153050708757500991138918254397680484615955342938750521219865907 : Int) * (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) = (217261411741355528031015484889260221812400728600770899870612489253031075347259247105141546317095286596787482699521257037827 : Int) * 3626782237247099072008689 * 7401234084852561312681343965416467485950952904530540949409936621521680090936555474705256509187199865 := rfl
  have hBridge23 : ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH1) = N3.frac (217261411741355528031015484889260221812400728600770899870612489253031075347259247105141546317095286596787482699521257037827) (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 + (217261411741355528031015484889260221812400728600770899870612489253031075347259247105141546317095286596787482699521257037827 : Int) * 1) * (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) = (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812 : Int) * 1 * 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH1)) = N3.frac (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812) (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812 : Int) * 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 = (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812 : Int) * 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F04LogY ^ 2) * q11EdgeS003G027082F04LogH1)) = q11EdgeS003G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 0 5 q11EdgeS003G027082F04LogH1 q11EdgeS003G027082F04LogH0 q11EdgeS003G027082F04LogH1_exact hBridge32
theorem q11EdgeS003G027082F04LogP0_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F04LogP0 := by
  have hBridge1 : q11EdgeS003G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F04LogP1_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F04LogP1 := by
  have hBridge1 : q11EdgeS003G027082F04LogP1 = N3.frac (86796229465130859352561) (3626782237247099072008689) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (86796229465130859352561 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP0 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86796229465130859352561 : Int) * 3626782237247099072008689 = (86796229465130859352561 : Int) * 3626782237247099072008689 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP0 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 0 q11EdgeS003G027082F04LogP0 q11EdgeS003G027082F04LogP1 q11EdgeS003G027082F04LogP0_exact hBridge19
theorem q11EdgeS003G027082F04LogP2_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F04LogP2 := by
  have hBridge1 : q11EdgeS003G027082F04LogP2 = N3.frac (7533585449363650383010068906989882684097258721) (13153549396411073219341652301102141271673291498721) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP1 = N3.frac (86796229465130859352561) (3626782237247099072008689) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13153549396411073219341652301102141271673291498721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86796229465130859352561 : Int) * (86796229465130859352561 : Int) * (13153549396411073219341652301102141271673291498721 : Int) = (7533585449363650383010068906989882684097258721 : Int) * 3626782237247099072008689 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP1 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (7533585449363650383010068906989882684097258721) (13153549396411073219341652301102141271673291498721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13153549396411073219341652301102141271673291498721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13153549396411073219341652301102141271673291498721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7533585449363650383010068906989882684097258721 : Int) * 13153549396411073219341652301102141271673291498721 = (7533585449363650383010068906989882684097258721 : Int) * 13153549396411073219341652301102141271673291498721 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP1 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 1 q11EdgeS003G027082F04LogP1 q11EdgeS003G027082F04LogP2 q11EdgeS003G027082F04LogP1_exact hBridge19
theorem q11EdgeS003G027082F04LogP3_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F04LogP3 := by
  have hBridge1 : q11EdgeS003G027082F04LogP3 = N3.frac (653886811358138376988143775795123857173848467300806726431984970934481) (47705059307655981751488336913596212036521148177172077740906017516744386769) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP2 = N3.frac (7533585449363650383010068906989882684097258721) (13153549396411073219341652301102141271673291498721) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (13153549396411073219341652301102141271673291498721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47705059307655981751488336913596212036521148177172077740906017516744386769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7533585449363650383010068906989882684097258721 : Int) * (86796229465130859352561 : Int) * (47705059307655981751488336913596212036521148177172077740906017516744386769 : Int) = (653886811358138376988143775795123857173848467300806726431984970934481 : Int) * 13153549396411073219341652301102141271673291498721 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP2 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (653886811358138376988143775795123857173848467300806726431984970934481) (47705059307655981751488336913596212036521148177172077740906017516744386769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47705059307655981751488336913596212036521148177172077740906017516744386769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47705059307655981751488336913596212036521148177172077740906017516744386769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (653886811358138376988143775795123857173848467300806726431984970934481 : Int) * 47705059307655981751488336913596212036521148177172077740906017516744386769 = (653886811358138376988143775795123857173848467300806726431984970934481 : Int) * 47705059307655981751488336913596212036521148177172077740906017516744386769 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP2 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 2 q11EdgeS003G027082F04LogP2 q11EdgeS003G027082F04LogP3 q11EdgeS003G027082F04LogP2_exact hBridge19
theorem q11EdgeS003G027082F04LogP4_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F04LogP4 := by
  have hBridge1 : q11EdgeS003G027082F04LogP4 = N3.frac (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841) (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP3 = N3.frac (653886811358138376988143775795123857173848467300806726431984970934481) (47705059307655981751488336913596212036521148177172077740906017516744386769) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (47705059307655981751488336913596212036521148177172077740906017516744386769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (653886811358138376988143775795123857173848467300806726431984970934481 : Int) * (86796229465130859352561 : Int) * (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 : Int) = (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841 : Int) * 47705059307655981751488336913596212036521148177172077740906017516744386769 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP3 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841) (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841 : Int) * 173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 = (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841 : Int) * 173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP3 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 3 q11EdgeS003G027082F04LogP3 q11EdgeS003G027082F04LogP4 q11EdgeS003G027082F04LogP3_exact hBridge19
theorem q11EdgeS003G027082F04LogP5_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F04LogP5 := by
  have hBridge1 : q11EdgeS003G027082F04LogP5 = N3.frac (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801) (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP4 = N3.frac (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841) (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56754909722863714069068105477435998971030969815909944652657754000114451755581233586810555841 : Int) * (86796229465130859352561 : Int) * (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 : Int) = (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801 : Int) * 173015861723826108608135313477268071100152145820194463752440076866740573554361037071031970344635841 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP4 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801) (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801 : Int) * 627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 = (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801 : Int) * 627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP4 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 4 q11EdgeS003G027082F04LogP4 q11EdgeS003G027082F04LogP5 q11EdgeS003G027082F04LogP4_exact hBridge19
theorem q11EdgeS003G027082F04LogP6_exact : (q11EdgeS003G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F04LogP6 := by
  have hBridge1 : q11EdgeS003G027082F04LogP6 = N3.frac (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361) (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361) := rfl
  have hBridge2 : q11EdgeS003G027082F04LogP5 = N3.frac (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801) (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449) := rfl
  have hBridge3 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hInt4 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge8 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge10 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge9.trans hBridge8
  have hInt11 : (627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4926112167578465394001976091294276425660500076382871738752322047019783728556472229925208832305043792191313796858801 : Int) * (86796229465130859352561 : Int) * (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 : Int) = (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361 : Int) * 627490854061972789251559035160742316221642971660996673583857989035006578679073778352042719961859477377957550279364092822449 * 3626782237247099072008689 := rfl
  have hBridge15 : (q11EdgeS003G027082F04LogP5 * (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361) (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361 : Int) * 2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 = (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361 : Int) * 2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 := rfl
  have hBridge19 : (q11EdgeS003G027082F04LogP5 * (q11EdgeS003G027082F04LogY ^ 2)) = q11EdgeS003G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04LogY ^ 2) 5 q11EdgeS003G027082F04LogP5 q11EdgeS003G027082F04LogP6 q11EdgeS003G027082F04LogP5_exact hBridge19
def q11EdgeS003G027082F04LogPositive : QI := ⟨((4229798454329 : Rat) / 1099511627776), ((4229798454463 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F04LogPositive_exact : logPos q11EdgeS003G027082F04LogArgument q11EdgeS003G027082F04LogK = q11EdgeS003G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082F04LogArgument q11EdgeS003G027082F04LogK q11EdgeS003G027082F04LogDown q11EdgeS003G027082F04LogUp q11EdgeS003G027082F04LogY q11EdgeS003G027082F04LogH0 q11EdgeS003G027082F04LogP6 q11EdgeS003G027082F04LogPositive
    q11EdgeS003G027082F04LogDown_exact q11EdgeS003G027082F04LogUp_exact q11EdgeS003G027082F04LogY_exact q11EdgeS003G027082F04LogH0_exact q11EdgeS003G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04LogDown = N3.frac (804899629607) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082F04LogUp = N3.frac (100612453701) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G027082F04LogY = N3.frac (-294611998169) (1904411257383) := rfl
  have hBridge7 : q11EdgeS003G027082F04LogH0 = N3.frac (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812) (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985) := rfl
  have hBridge8 : q11EdgeS003G027082F04LogP6 = N3.frac (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361) (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (804899629607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804899629606 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1904411257383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1904411257382 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-294611998169 : Int) * 1 < (0 : Int) * 1904411257383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294611998168 rfl
  have hBridge16 : q11EdgeS003G027082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082F04LogY) = N3.frac (294611998169) (1904411257383) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-294611998169) (1904411257383))
  have hInt18 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-294611998169 : Int) * (27059925724392413734903263100098792637960461182987850825402315353528312496618748654386969011352195152209416022427874116664812 : Int) * (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) = (-7972178787967973793904810599838430760373918069936812281322672069622043788943502597257324928189952658396851149504080112193416085330729228 : Int) * 1904411257383 * 26842664312651058206872247615209532416148060454387079925531702864275281421271489407281827465035099865612628539728352859626985 := rfl
  have hBridge22 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0) = N3.frac (-7972178787967973793904810599838430760373918069936812281322672069622043788943502597257324928189952658396851149504080112193416085330729228) (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7972178787967973793904810599838430760373918069936812281322672069622043788943502597257324928189952658396851149504080112193416085330729228 : Int) * (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) = (-15944357575935947587809621199676861520747836139873624562645344139244087577887005194514649856379905316793702299008160224386832170661458456 : Int) * 1 * 51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) = N3.frac (-15944357575935947587809621199676861520747836139873624562645344139244087577887005194514649856379905316793702299008160224386832170661458456) (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4334007117791578086644760526108804376882369082351328536356664676223868997213451933148943604709741166632426448109264980508605074537496866164775287018899272112263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294611998169 : Int) * (427567962068113643579249333800046847846830149257964660919197030837190701095469211977765808119927474621159204343877795351676394374394739361 : Int) * (4334007117791578086644760526108804376882369082351328536356664676223868997213451933148943604709741166632426448109264980508605074537496866164775287018899272112263 : Int) = (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 1904411257383 * 2275772683546974616967552008022094965914133278202007336068427716981123254098514146111882958035303187511512030141478980432438509279339403269862259361 := rfl
  have hBridge32 : ((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) = N3.frac (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009) (4334007117791578086644760526108804376882369082351328536356664676223868997213451933148943604709741166632426448109264980508605074537496866164775287018899272112263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1904411257383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-294611998169 : Int) * (-294611998169 : Int) * (3626782237247099072008689 : Int) = (86796229465130859352561 : Int) * 1904411257383 * 1904411257383 := rfl
  have hBridge37 : (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) = N3.frac (86796229465130859352561) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082F04LogY ^ 2) = (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogY) := pow_two q11EdgeS003G027082F04LogY
  have hBridge39 : (q11EdgeS003G027082F04LogY ^ 2) = N3.frac (86796229465130859352561) (3626782237247099072008689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3626782237247099072008689 - (86796229465130859352561 : Int) * 1) * (3626782237247099072008689 : Int) = (3539986007781968212656128 : Int) * 1 * 3626782237247099072008689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2)) = N3.frac (3539986007781968212656128) (3626782237247099072008689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4334007117791578086644760526108804376882369082351328536356664676223868997213451933148943604709741166632426448109264980508605074537496866164775287018899272112263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3626782237247099072008689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4230285567477357017466085521202770352429315609898914329554883016185117313844475912679197143848627622351562253267238841707751177213156795197776362612160280395776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3539986007781968212656128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 3626782237247099072008689 * (4230285567477357017466085521202770352429315609898914329554883016185117313844475912679197143848627622351562253267238841707751177213156795197776362612160280395776 : Int) = (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 4334007117791578086644760526108804376882369082351328536356664676223868997213451933148943604709741166632426448109264980508605074537496866164775287018899272112263 * (3539986007781968212656128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))) = N3.frac (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009) (4230285567477357017466085521202770352429315609898914329554883016185117313844475912679197143848627622351562253267238841707751177213156795197776362612160280395776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4230285567477357017466085521202770352429315609898914329554883016185117313844475912679197143848627622351562253267238841707751177213156795197776362612160280395776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * (2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 : Int) = (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 1 * 4230285567477357017466085521202770352429315609898914329554883016185117313844475912679197143848627622351562253267238841707751177213156795197776362612160280395776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2)))) = N3.frac (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009) (2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G027082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G027082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((100612453701 : Int) * 1099511627776 - (804899629607 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (804899629607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (804899629607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (804899629607 : Int) = (1 : Int) * 1099511627776 * (804899629607 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) / q11EdgeS003G027082F04LogDown) = N3.frac (1) (804899629607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15944357575935947587809621199676861520747836139873624562645344139244087577887005194514649856379905316793702299008160224386832170661458456 : Int) * 2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 - (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255) * (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) = (-253992612296982699219617953375739643228990827960238863240714413052465542780984001461610485078476634844910023220086798467397449871767136765521612983246502614736121 : Int) * 51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 * 2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) = N3.frac (-253992612296982699219617953375739643228990827960238863240714413052465542780984001461610485078476634844910023220086798467397449871767136765521612983246502614736121) (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-253992612296982699219617953375739643228990827960238863240714413052465542780984001461610485078476634844910023220086798467397449871767136765521612983246502614736121 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) * (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Int) = (298758557457230675456822873451518272068791480538788521591670689114611987832921379156102498271326443420238347713140796460821447119247589611643162674861685626903963270360685694551 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogK : Rat) * L2.lo)) = N3.frac (298758557457230675456822873451518272068791480538788521591670689114611987832921379156102498271326443420238347713140796460821447119247589611643162674861685626903963270360685694551) (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15944357575935947587809621199676861520747836139873624562645344139244087577887005194514649856379905316793702299008160224386832170661458456 : Int) * 2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 + (125966651657934158215453723335893871749964545525641481391393181505956663368242201773389413130538878485501749478816021890507842610509704853106164230009 : Int) * 51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255) * (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) = (-253992612199988377443008651549840276260352546712766163185970472381092793021397370668063989712966786734395086786250451368709113016076097955429140246354756157629191 : Int) * 51119472095165583193875098412528508783644025823435997199571548256583631282529816464730750438933558003300320240947783638657730200207280255 * 2115142783738678508733042760601385176214657804949457164777441508092558656922237956339598571924313811175781126633619420853875588606578397598888181306080140197888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) = N3.frac (-253992612199988377443008651549840276260352546712766163185970472381092793021397370668063989712966786734395086786250451368709113016076097955429140246354756157629191) (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (804899629607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-253992612199988377443008651549840276260352546712766163185970472381092793021397370668063989712966786734395086786250451368709113016076097955429140246354756157629191 : Int) * 804899629607 + (1 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) * (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) = (-253992612198976661271469355797800777008274301256361376766485322324188208591436660207941625358023755338438957255027490513919594609960017575050344106810700419097351 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 * 804899629607 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) / q11EdgeS003G027082F04LogDown)) = N3.frac (-253992612198976661271469355797800777008274301256361376766485322324188208591436660207941625358023755338438957255027490513919594609960017575050344106810700419097351) (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-253992612198976661271469355797800777008274301256361376766485322324188208591436660207941625358023755338438957255027490513919594609960017575050344106810700419097351 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880) * (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Int) = (298758557466577259581677397816788430223840790792014485778461627516569555070792857345319366692684861807233237798952838015968037320084799318201745122497049996686621055663519740329 : Int) * 814329971739391225862221462831533292842643254905541008439314980615635082915061613190745450190860817302675733753943477028742101613532683075571949802840853976186880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) / q11EdgeS003G027082F04LogDown)) + ((q11EdgeS003G027082F04LogK : Rat) * L2.hi)) = N3.frac (298758557466577259581677397816788430223840790792014485778461627516569555070792857345319366692684861807233237798952838015968037320084799318201745122497049996686621055663519740329) (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4229798454329 : Int) * 77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 ≤ (298758557457230675456822873451518272068791480538788521591670689114611987832921379156102498271326443420238347713140796460821447119247589611643162674861685626903963270360685694551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53412717927848507714855251336284062420536185758843267242583092991335576404034581476289690159828017695790227759954253627430005504490905918467713447780092667993902651287143448576 rfl
  have hInt115 : (298758557457230675456822873451518272068791480538788521591670689114611987832921379156102498271326443420238347713140796460821447119247589611643162674861685626903963270360685694551 : Int) * 1099511627776 < ((4229798454329 : Int)+1) * 77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24247839984919973145113073595006878135288404438294661571285904641228499343938060772888762350134142157446517478725963832128681859470569747156137355866076420006097348712856551423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogK : Rat) * L2.lo))) = N3.frac (4229798454329) 1099511627776 := root129_rdn_cert (4229798454329 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4229798454463 : Int)-1) * 77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 < (298758557466577259581677397816788430223840790792014485778461627516569555070792857345319366692684861807233237798952838015968037320084799318201745122497049996686621055663519740329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236440793759057395512830529817078566392327705083535140919346453350679232793090980561552140460664460705244096467193524655788545708932493157316885442052817872093430647623778303 rfl
  have hInt119 : (298758557466577259581677397816788430223840790792014485778461627516569555070792857345319366692684861807233237798952838015968037320084799318201745122497049996686621055663519740329 : Int) * 1099511627776 ≤ (4229798454463 : Int) * 77660557912768480859968324931290940555824590197137928813868997632564075747972642249178452509962159853236745238680217459558687363961475665623850803646169088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76424117119009423464455494401473861989432262492054393672949651179213396515179551268616900369501495392531501142213023934902898818252543172466533918204116270127906569352376221696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) / q11EdgeS003G027082F04LogDown)) + ((q11EdgeS003G027082F04LogK : Rat) * L2.hi))) = N3.frac (4229798454463) 1099511627776 := root129_rup_cert (4229798454463 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082F04LogPositive.lo = N3.frac (4229798454329) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082F04LogPositive.hi = N3.frac (4229798454463) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4229798454329 : Int) * 1099511627776 = (4229798454329 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogK : Rat) * L2.lo))) = q11EdgeS003G027082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4229798454463 : Int) * 1099511627776 = (4229798454463 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082F04LogY * q11EdgeS003G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F04LogY) * q11EdgeS003G027082F04LogP6) / ((1 : Rat) - (q11EdgeS003G027082F04LogY ^ 2))))) + ((q11EdgeS003G027082F04LogUp - q11EdgeS003G027082F04LogDown) / q11EdgeS003G027082F04LogDown)) + ((q11EdgeS003G027082F04LogK : Rat) * L2.hi))) = q11EdgeS003G027082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082F04LogValue : QI := ⟨((4229798454329 : Rat) / 1099511627776), ((4229798454463 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F04LogValue_exact : logI q11EdgeS003G027082F04LogArgument = q11EdgeS003G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082F04LogArgument q11EdgeS003G027082F04LogK q11EdgeS003G027082F04LogPositive q11EdgeS003G027082F04LogValue q11EdgeS003G027082F04LogK_exact q11EdgeS003G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04LogArgument = N3.frac (775159430612720451830881675119650441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (775159430612720451830881675119650441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775159430612720451830881675119650440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F04LogPositive.lo = N3.frac (4229798454329) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082F04LogPositive.hi = N3.frac (4229798454463) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082F04LogValue.lo = N3.frac (4229798454329) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082F04LogValue.hi = N3.frac (4229798454463) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4229798454329 : Int) * 1099511627776 = (4229798454329 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082F04LogPositive.lo = q11EdgeS003G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4229798454463 : Int) * 1099511627776 = (4229798454463 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082F04LogPositive.hi = q11EdgeS003G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082F04AtanMagnitude : Rat := ((879079867341831229 : Rat) / 48764920250000000)
def q11EdgeS003G027082F04AtanReduced : Rat := ((48764920250000000 : Rat) / 879079867341831229)
def q11EdgeS003G027082F04AtanRatio : Rat := ((48764920250000000 : Rat) / 879079867341831229)
def q11EdgeS003G027082F04AtanDown : Rat := ((15248215445 : Rat) / 274877906944)
def q11EdgeS003G027082F04AtanUp : Rat := ((60992861781 : Rat) / 1099511627776)
def q11EdgeS003G027082F04AtanIndex : Nat := 0
theorem q11EdgeS003G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082F04AtanArgument = q11EdgeS003G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082F04AtanArgument = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (879079867341831229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 879079867341831229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082F04AtanMagnitude = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (879079867341831229 : Int) * 48764920250000000 = (879079867341831229 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082F04AtanArgument = q11EdgeS003G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082F04AtanMagnitude = q11EdgeS003G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G027082F04AtanMagnitude = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (879079867341831229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830314947091831228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (879079867341831229 : Int) = (48764920250000000 : Int) * 1 * (879079867341831229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082F04AtanMagnitude) = N3.frac (48764920250000000) (879079867341831229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082F04AtanReduced = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hInt14 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 879079867341831229 = (48764920250000000 : Int) * 879079867341831229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082F04AtanMagnitude) = q11EdgeS003G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082F04AtanIndex_exact : atIdx q11EdgeS003G027082F04AtanReduced = q11EdgeS003G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G027082F04AtanReduced = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (879079867341831229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879079867341831228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48764920250000000 : Int) * 8 < (1 : Int) * 879079867341831229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488960505341831228 rfl
  have hBridge13 : q11EdgeS003G027082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G027082F04AtanIndex]
theorem q11EdgeS003G027082F04AtanRatio_exact : (q11EdgeS003G027082F04AtanReduced - (q11EdgeS003G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082F04AtanReduced * ((q11EdgeS003G027082F04AtanIndex : Rat) / 4)) = q11EdgeS003G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G027082F04AtanReduced = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G027082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G027082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G027082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 1 - (0 : Int) * 879079867341831229) * (879079867341831229 : Int) = (48764920250000000 : Int) * 879079867341831229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G027082F04AtanReduced - ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (48764920250000000) (879079867341831229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 879079867341831229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G027082F04AtanReduced * ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082F04AtanReduced * ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48764920250000000 : Int) * 1 * (879079867341831229 : Int) = (48764920250000000 : Int) * 879079867341831229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F04AtanReduced - ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F04AtanReduced * ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48764920250000000) (879079867341831229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082F04AtanRatio = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hInt35 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (879079867341831229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48764920250000000 : Int) * 879079867341831229 = (48764920250000000 : Int) * 879079867341831229 := rfl
  have hBridge38 : ((q11EdgeS003G027082F04AtanReduced - ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F04AtanReduced * ((q11EdgeS003G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082F04AtanDown_exact : rdn q11EdgeS003G027082F04AtanRatio = q11EdgeS003G027082F04AtanDown := by
  have hBridge1 : q11EdgeS003G027082F04AtanRatio = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hInt2 : 0 < (879079867341831229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60992861780 : Int) * 879079867341831229 ≤ (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83276701515472380 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 < ((60992861780 : Int)+1) * 879079867341831229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795803165826358848 rfl
  have hBridge5 : (rdn q11EdgeS003G027082F04AtanRatio) = N3.frac (60992861780) 1099511627776 := root129_rdn_cert (60992861780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60992861780 : Int) * 274877906944 = (15248215445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082F04AtanRatio) = q11EdgeS003G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082F04AtanUp_exact : rup q11EdgeS003G027082F04AtanRatio = q11EdgeS003G027082F04AtanUp := by
  have hBridge1 : q11EdgeS003G027082F04AtanRatio = N3.frac (48764920250000000) (879079867341831229) := rfl
  have hInt2 : 0 < (879079867341831229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60992861781 : Int)-1) * 879079867341831229 < (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83276701515472379 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 ≤ (60992861781 : Int) * 879079867341831229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795803165826358849 rfl
  have hBridge5 : (rup q11EdgeS003G027082F04AtanRatio) = N3.frac (60992861781) 1099511627776 := root129_rup_cert (60992861781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F04AtanUp = N3.frac (60992861781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60992861781 : Int) * 1099511627776 = (60992861781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082F04AtanRatio) = q11EdgeS003G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082F04AtanH0 : Rat := ((1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G027082F04AtanH1 : Rat := ((7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G027082F04AtanH2 : Rat := ((298276400986728758072941260601595415759203150355389366077322925026637133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G027082F04AtanH3 : Rat := ((563840770460827630068738737112555745872209409679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G027082F04AtanH4 : Rat := ((829043928316743328678271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F04AtanP1 : Rat := ((232508074257136548025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G027082F04AtanP2 : Rat := ((54060004594762123138721712030213131400625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G027082F04AtanP3 : Rat := ((12569387562660094706847791426038364234035360259632445827515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G027082F04AtanP4 : Rat := ((2922484096785701865597559734960308934552743942220755680214149049031432374250390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G027082F04AtanP5 : Rat := ((679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G027082F04AtanP6 : Rat := ((157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G027082F04AtanH6_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 6 0 = q11EdgeS003G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082F04AtanH5_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 5 1 = q11EdgeS003G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-232508074257136548025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH6)) = q11EdgeS003G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 5 0 q11EdgeS003G027082F04AtanH6 q11EdgeS003G027082F04AtanH5 q11EdgeS003G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a78ad5fa7bbda4f : q11EdgeS003G027082F04AtanH4 = N3.frac (829043928316743328678271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanH4_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 4 2 = q11EdgeS003G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH4 = N3.frac (829043928316743328678271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a78ad5fa7bbda4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-232508074257136548025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-232508074257136548025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH5) = N3.frac (-232508074257136548025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-232508074257136548025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829043928316743328678271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH5)) = N3.frac (829043928316743328678271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829043928316743328678271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829043928316743328678271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH5)) = q11EdgeS003G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 4 1 q11EdgeS003G027082F04AtanH5 q11EdgeS003G027082F04AtanH4 q11EdgeS003G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4d2d6c306672aa5 : q11EdgeS003G027082F04AtanH3 = N3.frac (563840770460827630068738737112555745872209409679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanH3_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 3 3 = q11EdgeS003G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH3 = N3.frac (563840770460827630068738737112555745872209409679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4d2d6c306672aa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH4 = N3.frac (829043928316743328678271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a78ad5fa7bbda4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-232508074257136548025 : Int) * (829043928316743328678271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-192759407247497547191786684206332590765464775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH4) = N3.frac (-192759407247497547191786684206332590765464775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-192759407247497547191786684206332590765464775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563840770460827630068738737112555745872209409679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH4)) = N3.frac (563840770460827630068738737112555745872209409679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563840770460827630068738737112555745872209409679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563840770460827630068738737112555745872209409679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH4)) = q11EdgeS003G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 3 2 q11EdgeS003G027082F04AtanH4 q11EdgeS003G027082F04AtanH3 q11EdgeS003G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa473fdc3dddb002 : q11EdgeS003G027082F04AtanH2 = N3.frac (298276400986728758072941260601595415759203150355389366077322925026637133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanH2_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 2 4 = q11EdgeS003G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH2 = N3.frac (298276400986728758072941260601595415759203150355389366077322925026637133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa473fdc3dddb002
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH3 = N3.frac (563840770460827630068738737112555745872209409679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4d2d6c306672aa5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-232508074257136548025 : Int) * (563840770460827630068738737112555745872209409679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-131097531727507194065320536655649830017101400348100318630781083333975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH3) = N3.frac (-131097531727507194065320536655649830017101400348100318630781083333975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-131097531727507194065320536655649830017101400348100318630781083333975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298276400986728758072941260601595415759203150355389366077322925026637133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH3)) = N3.frac (298276400986728758072941260601595415759203150355389366077322925026637133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298276400986728758072941260601595415759203150355389366077322925026637133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298276400986728758072941260601595415759203150355389366077322925026637133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH3)) = q11EdgeS003G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 2 3 q11EdgeS003G027082F04AtanH3 q11EdgeS003G027082F04AtanH2 q11EdgeS003G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c6b226ad687728e : q11EdgeS003G027082F04AtanH1 = N3.frac (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanH1_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 1 5 = q11EdgeS003G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH1 = N3.frac (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c6b226ad687728e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH2 = N3.frac (298276400986728758072941260601595415759203150355389366077322925026637133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa473fdc3dddb002
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-232508074257136548025 : Int) * (298276400986728758072941260601595415759203150355389366077322925026637133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-13870334317954753441399932141096099671017550455970035946761832384381130133051439110780562465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH2) = N3.frac (-13870334317954753441399932141096099671017550455970035946761832384381130133051439110780562465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-13870334317954753441399932141096099671017550455970035946761832384381130133051439110780562465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH2)) = N3.frac (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH2)) = q11EdgeS003G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 1 4 q11EdgeS003G027082F04AtanH2 q11EdgeS003G027082F04AtanH1 q11EdgeS003G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba26eda9e8702f72 : q11EdgeS003G027082F04AtanH0 = N3.frac (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanH0_exact : hsum (-q11EdgeS003G027082F04AtanDown ^ 2) 0 6 = q11EdgeS003G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge8 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (-232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082F04AtanH0 = N3.frac (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba26eda9e8702f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F04AtanH1 = N3.frac (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c6b226ad687728e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-232508074257136548025 : Int) * (7515014634214305821406775332219965583575209632533330346404413268429412153792241026943056139231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1747301580615367671181501960033374700457122535951406422523592255173975923299872511924429361303394124979643118068775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH1) = N3.frac (-1747301580615367671181501960033374700457122535951406422523592255173975923299872511924429361303394124979643118068775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1747301580615367671181501960033374700457122535951406422523592255173975923299872511924429361303394124979643118068775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH1)) = N3.frac (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F04AtanDown ^ 2)) * q11EdgeS003G027082F04AtanH1)) = q11EdgeS003G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F04AtanDown ^ 2) 0 5 q11EdgeS003G027082F04AtanH1 q11EdgeS003G027082F04AtanH0 q11EdgeS003G027082F04AtanH1_exact hBridge33
theorem q11EdgeS003G027082F04AtanP0_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f1d56386c1fb482 : q11EdgeS003G027082F04AtanP1 = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP1_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP1 = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f1d56386c1fb482
  have hBridge2 : q11EdgeS003G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP0 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232508074257136548025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (232508074257136548025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP0 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 0 q11EdgeS003G027082F04AtanP0 q11EdgeS003G027082F04AtanP1 q11EdgeS003G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_872c3713a760ce39 : q11EdgeS003G027082F04AtanP2 = N3.frac (54060004594762123138721712030213131400625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP2_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP2 = N3.frac (54060004594762123138721712030213131400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_872c3713a760ce39
  have hBridge2 : q11EdgeS003G027082F04AtanP1 = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f1d56386c1fb482
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232508074257136548025 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54060004594762123138721712030213131400625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP1 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (54060004594762123138721712030213131400625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54060004594762123138721712030213131400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54060004594762123138721712030213131400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP1 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 1 q11EdgeS003G027082F04AtanP1 q11EdgeS003G027082F04AtanP2 q11EdgeS003G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2330c85dd761207c : q11EdgeS003G027082F04AtanP3 = N3.frac (12569387562660094706847791426038364234035360259632445827515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP3_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP3 = N3.frac (12569387562660094706847791426038364234035360259632445827515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2330c85dd761207c
  have hBridge2 : q11EdgeS003G027082F04AtanP2 = N3.frac (54060004594762123138721712030213131400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_872c3713a760ce39
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54060004594762123138721712030213131400625 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12569387562660094706847791426038364234035360259632445827515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP2 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (12569387562660094706847791426038364234035360259632445827515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12569387562660094706847791426038364234035360259632445827515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12569387562660094706847791426038364234035360259632445827515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP2 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 2 q11EdgeS003G027082F04AtanP2 q11EdgeS003G027082F04AtanP3 q11EdgeS003G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a5a92cad0ad81c7 : q11EdgeS003G027082F04AtanP4 = N3.frac (2922484096785701865597559734960308934552743942220755680214149049031432374250390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP4_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP4 = N3.frac (2922484096785701865597559734960308934552743942220755680214149049031432374250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3a5a92cad0ad81c7
  have hBridge2 : q11EdgeS003G027082F04AtanP3 = N3.frac (12569387562660094706847791426038364234035360259632445827515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2330c85dd761207c
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12569387562660094706847791426038364234035360259632445827515625 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2922484096785701865597559734960308934552743942220755680214149049031432374250390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP3 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (2922484096785701865597559734960308934552743942220755680214149049031432374250390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2922484096785701865597559734960308934552743942220755680214149049031432374250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2922484096785701865597559734960308934552743942220755680214149049031432374250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP3 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 3 q11EdgeS003G027082F04AtanP3 q11EdgeS003G027082F04AtanP4 q11EdgeS003G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0448d6a4fc143d57 : q11EdgeS003G027082F04AtanP5 = N3.frac (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP5_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP5 = N3.frac (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0448d6a4fc143d57
  have hBridge2 : q11EdgeS003G027082F04AtanP4 = N3.frac (2922484096785701865597559734960308934552743942220755680214149049031432374250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3a5a92cad0ad81c7
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2922484096785701865597559734960308934552743942220755680214149049031432374250390625 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP4 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP4 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 4 q11EdgeS003G027082F04AtanP4 q11EdgeS003G027082F04AtanP5 q11EdgeS003G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0c716ebca054d0b0 : q11EdgeS003G027082F04AtanP6 = N3.frac (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanP6_exact : (q11EdgeS003G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G027082F04AtanP6 = N3.frac (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0c716ebca054d0b0
  have hBridge2 : q11EdgeS003G027082F04AtanP5 = N3.frac (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0448d6a4fc143d57
  have hBridge3 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15248215445 : Int) * (15248215445 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232508074257136548025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F04AtanDown ^ 2) = (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanDown) := pow_two q11EdgeS003G027082F04AtanDown
  have hBridge10 : (q11EdgeS003G027082F04AtanDown ^ 2) = N3.frac (232508074257136548025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (679501149390750603813730848972130910929278295239373410625526871056406986028984508402381592320322265625 : Int) * (232508074257136548025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F04AtanP5 * (q11EdgeS003G027082F04AtanDown ^ 2)) = N3.frac (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F04AtanP5 * (q11EdgeS003G027082F04AtanDown ^ 2)) = q11EdgeS003G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F04AtanDown ^ 2) 5 q11EdgeS003G027082F04AtanP5 q11EdgeS003G027082F04AtanP6 q11EdgeS003G027082F04AtanP5_exact hBridge19
def q11EdgeS003G027082F04AtanSeries : QI := ⟨((25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Rat) / (9009 * 2 ^ 494)), ((25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G027082F04AtanShifted : QI := ⟨((25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Rat) / (9009 * 2 ^ 494)), ((25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G027082F04AtanPositive : QI := ⟨((66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G027082F04AtanValue : QI := ⟨((1666178411931 : Rat) / 1099511627776), ((1666178411933 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec23ac6c1470eef1 : q11EdgeS003G027082F04AtanSeries.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f1ead8359c66090 : q11EdgeS003G027082F04AtanSeries.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanSeries_exact : atser q11EdgeS003G027082F04AtanRatio = q11EdgeS003G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082F04AtanRatio q11EdgeS003G027082F04AtanDown q11EdgeS003G027082F04AtanUp q11EdgeS003G027082F04AtanH0 q11EdgeS003G027082F04AtanP6 q11EdgeS003G027082F04AtanSeries
    q11EdgeS003G027082F04AtanDown_exact q11EdgeS003G027082F04AtanUp_exact q11EdgeS003G027082F04AtanH0_exact q11EdgeS003G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04AtanDown = N3.frac (15248215445) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G027082F04AtanUp = N3.frac (60992861781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F04AtanH0 = N3.frac (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba26eda9e8702f72
  have hBridge7 : q11EdgeS003G027082F04AtanP6 = N3.frac (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0c716ebca054d0b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15248215445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15248215445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (15248215445 : Int) * (1704852091800720513210654422377436898232059084616083252382986865816218848304673062094955977803399514567457431712095193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (25995951997636304391667027301853186931134976528195522544392093382571010774219427851111751797336873651533006904612402715212855885 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) = N3.frac (25995951997636304391667027301853186931134976528195522544392093382571010774219427851111751797336873651533006904612402715212855885) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15248215445 : Int) * (157989503700354276240425056577242188377178408500863446413761657896790369252067873671462040130241331377835673688359619140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) = N3.frac (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat)) = N3.frac (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((25995951997636304391667027301853186931134976528195522544392093382571010774219427851111751797336873651533006904612402715212855885 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) - ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat))) = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((25995951997636304391667027301853186931134976528195522544392093382571010774219427851111751797336873651533006904612402715212855885 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2409057990471626726941045881066103172318491294023385299442250372490645124356634449505496336045155680692877050206825261294395751953125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25534581780016585191158002982558629001263238354201275555311851349641575641395265724358295919113816738498155196320951045727940136751804258313609553315305 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) + ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat))) = N3.frac (25534581780016585191158002982558629001263238354201275555311851349641575641395265724358295919113816738498155196320951045727940136751804258313609553315305) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60992861781 : Int) * 274877906944 - (15248215445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G027082F04AtanUp - q11EdgeS003G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((25534581780016585191158002982558629001263238354201275555311851349641575641395265724358295919113816738498155196320951045727940136751804258313609553315305 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) + ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F04AtanUp - q11EdgeS003G027082F04AtanDown)) = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082F04AtanSeries.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec23ac6c1470eef1
  have hBridge52 : q11EdgeS003G027082F04AtanSeries.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f1ead8359c66090
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) - ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat))) = q11EdgeS003G027082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanH0) + ((q11EdgeS003G027082F04AtanDown * q11EdgeS003G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F04AtanUp - q11EdgeS003G027082F04AtanDown)) = q11EdgeS003G027082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_deec4bb22bc39d67 : q11EdgeS003G027082F04AtanShifted.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60677f203362fcb8 : q11EdgeS003G027082F04AtanShifted.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanShifted_exact : atanS q11EdgeS003G027082F04AtanReduced = q11EdgeS003G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082F04AtanReduced q11EdgeS003G027082F04AtanRatio q11EdgeS003G027082F04AtanIndex q11EdgeS003G027082F04AtanSeries q11EdgeS003G027082F04AtanShifted
    q11EdgeS003G027082F04AtanIndex_exact q11EdgeS003G027082F04AtanRatio_exact q11EdgeS003G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04AtanSeries.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec23ac6c1470eef1
  have hBridge5 : q11EdgeS003G027082F04AtanSeries.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f1ead8359c66090
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G027082F04AtanSeries.lo) = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G027082F04AtanSeries.hi) = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G027082F04AtanShifted.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_deec4bb22bc39d67
  have hBridge17 : q11EdgeS003G027082F04AtanShifted.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60677f203362fcb8
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G027082F04AtanSeries.lo) = q11EdgeS003G027082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G027082F04AtanSeries.hi) = q11EdgeS003G027082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G027082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8820b1bb48c115a6 : q11EdgeS003G027082F04AtanPositive.lo = N3.frac (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cd6545ad1b7deb3 : q11EdgeS003G027082F04AtanPositive.hi = N3.frac (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F04AtanPositive_exact : atanP q11EdgeS003G027082F04AtanMagnitude = q11EdgeS003G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082F04AtanMagnitude q11EdgeS003G027082F04AtanReduced q11EdgeS003G027082F04AtanShifted q11EdgeS003G027082F04AtanPositive
    q11EdgeS003G027082F04AtanReduced_exact q11EdgeS003G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04AtanMagnitude = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (879079867341831229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830314947091831228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082F04AtanShifted.lo = N3.frac (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_deec4bb22bc39d67
  have hBridge24 : q11EdgeS003G027082F04AtanShifted.hi = N3.frac (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60677f203362fcb8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (25534581780435662955457466821083995925120072456600760676491502447566436134478042002541566440153538669754494137897713257385594664560009904782229677213161 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F04AtanShifted.hi) = N3.frac (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (25534581780016581852203628188883985460973647196582278721882917833229550614436249452324153560818469723880233437735177605400348550091992104281097346284055 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F04AtanShifted.lo) = N3.frac (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082F04AtanPositive.lo = N3.frac (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8820b1bb48c115a6
  have hBridge46 : q11EdgeS003G027082F04AtanPositive.hi = N3.frac (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cd6545ad1b7deb3
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F04AtanShifted.hi) = q11EdgeS003G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F04AtanShifted.lo) = q11EdgeS003G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082F04AtanValue_exact : atanI q11EdgeS003G027082F04AtanArgument = q11EdgeS003G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082F04AtanArgument q11EdgeS003G027082F04AtanMagnitude q11EdgeS003G027082F04AtanPositive q11EdgeS003G027082F04AtanValue
    q11EdgeS003G027082F04AtanMagnitude_exact q11EdgeS003G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04AtanArgument = N3.frac (879079867341831229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (879079867341831229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 879079867341831229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F04AtanPositive.lo = N3.frac (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8820b1bb48c115a6
  have hBridge10 : q11EdgeS003G027082F04AtanPositive.hi = N3.frac (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cd6545ad1b7deb3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1666178411931 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39875344307640047905565679721040809253696654739722137142145604316931148873367188663044324538303719352364408161048318160815712176868316822751936982171384978296052645888 rfl
  have hInt13 : (66591102962155806170100956230135889611618490503194040704488915945143971436862362350604760115191263300342956225827712625783354598861371810597397155486922836731329321063 : Int) * 1099511627776 < ((1666178411931 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4068144270167411488991835033969558322067596302885245823620247322545372993862918323930421840600966847915093124065357254285992218279664680879888323428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G027082F04AtanPositive.lo) = N3.frac (1666178411931) 1099511627776 := root129_rdn_cert (1666178411931 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1666178411933 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39875694663964181552489696751435425440519312625603089588104903663612023612793218706099673086320083049819271217661779738959736763830806283257590279466226466087675887615 rfl
  have hInt17 : (66591102962195772858787111836038386158483171965444365861097956527743567410838243663228089234778942474677764793171696625402119479179535269050043083900451326097632978841 : Int) * 1099511627776 ≤ (1666178411933 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4067793913843277842067818003574942135244938417004293377660947975864498254436888280875073292584603150460230067451895676141967631317175220374235026133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G027082F04AtanPositive.hi) = N3.frac (1666178411933) 1099511627776 := root129_rup_cert (1666178411933 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082F04AtanValue.lo = N3.frac (1666178411931) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082F04AtanValue.hi = N3.frac (1666178411933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666178411931 : Int) * 1099511627776 = (1666178411931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082F04AtanPositive.lo) = q11EdgeS003G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666178411933 : Int) * 1099511627776 = (1666178411933 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082F04AtanPositive.hi) = q11EdgeS003G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082F04 : EV := ⟨⟨((7571135013537 : Rat) / 1099511627776), ((7571135013997 : Rat) / 1099511627776)⟩, ⟨((4229798454329 : Rat) / 2199023255552), ((4229798454463 : Rat) / 2199023255552)⟩, ⟨((1666178411931 : Rat) / 1099511627776), ((1666178411933 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082F04AtU_exact : edge q11EdgeS003G027082F04U q11EdgeS003G027082Y = q11EdgeS003G027082F04 := by
  refine q11Edge082_exact q11EdgeS003G027082F04U q11EdgeS003G027082Y q11EdgeS003G027082F04LogArgument q11EdgeS003G027082F04AtanArgument q11EdgeS003G027082F04LogValue q11EdgeS003G027082F04AtanValue q11EdgeS003G027082F04
    q11EdgeS003G027082F04LogArgument_exact q11EdgeS003G027082F04AtanArgument_exact q11EdgeS003G027082F04LogValue_exact q11EdgeS003G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F04U = N3.frac (879079867341831229) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (879079867341831229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 879079867341831229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082F04LogValue.lo = N3.frac (4229798454329) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082F04LogValue.hi = N3.frac (4229798454463) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4229798454329 : Int) * (2199023255552 : Int) = (4229798454329 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) = N3.frac (4229798454329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4229798454463 : Int) * (2199023255552 : Int) = (4229798454463 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) = N3.frac (4229798454463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082F04AtanValue.lo = N3.frac (1666178411931) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082F04AtanValue.hi = N3.frac (1666178411933) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4229798454329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2030775198777 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (2030775198777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (879079867341831229 : Int) * (2030775198777 : Int) * (282855353091917695900712960000 : Int) = (1785213592341966104679661206933 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (1785213592341966104679661206933) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1666178411931 : Int) * (1767845956824485599379456 : Int) = (1015638217251085793784375 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.lo) = N3.frac (1015638217251085793784375) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1785213592341966104679661206933 : Int) * 1767845956824485599379456 + (1015638217251085793784375 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (1947715707102139831685161206933 : Int) * 282855353091917695900712960000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.lo)) = N3.frac (1947715707102139831685161206933) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4229798454463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2030775198911 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (2030775198911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (879079867341831229 : Int) * (2030775198911 : Int) * (282855353091917695900712960000 : Int) = (1785213592459762806903466591619 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (1785213592459762806903466591619) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1666178411933 : Int) * (1767845956824485599379456 : Int) = (1015638217252304916790625 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.hi) = N3.frac (1015638217252304916790625) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1785213592459762806903466591619 : Int) * 1767845956824485599379456 + (1015638217252304916790625 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (1947715707220131593589966591619 : Int) * 282855353091917695900712960000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.hi)) = N3.frac (1947715707220131593589966591619) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7571135013537 : Int) * 282855353091917695900712960000 ≤ (1947715707102139831685161206933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167410870383993962320267051008 rfl
  have hInt80 : (1947715707102139831685161206933 : Int) * 1099511627776 < ((7571135013537 : Int)+1) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115444482707923733580445908991 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.lo))) = N3.frac (7571135013537) 1099511627776 := root129_rdn_cert (7571135013537 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7571135013997 : Int)-1) * 282855353091917695900712960000 < (1947715707220131593589966591619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70117997304566416486741049343 rfl
  have hInt84 : (1947715707220131593589966591619 : Int) * 1099511627776 ≤ (7571135013997 : Int) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212737355787351279413971910656 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.hi))) = N3.frac (7571135013997) 1099511627776 := root129_rup_cert (7571135013997 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082F04.g.lo = N3.frac (7571135013537) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7571135013537 : Int) * 1099511627776 = (7571135013537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.lo))) = q11EdgeS003G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082F04.g.hi = N3.frac (7571135013997) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7571135013997 : Int) * 1099511627776 = (7571135013997 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F04AtanValue.hi))) = q11EdgeS003G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082F04.l.lo = N3.frac (4229798454329) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4229798454329 : Int) * 2199023255552 = (4229798454329 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.lo) = q11EdgeS003G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082F04.l.hi = N3.frac (4229798454463) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4229798454463 : Int) * 2199023255552 = (4229798454463 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F04LogValue.hi) = q11EdgeS003G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082F04.a.lo = N3.frac (1666178411931) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666178411931 : Int) * 1099511627776 = (1666178411931 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082F04AtanValue.lo = q11EdgeS003G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082F04.a.hi = N3.frac (1666178411933) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1666178411933 : Int) * 1099511627776 = (1666178411933 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082F04AtanValue.hi = q11EdgeS003G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082F04_exact : edge (q11EdgeS003G027082X + frequencyEdge 4) q11EdgeS003G027082Y = q11EdgeS003G027082F04 := by
  rw [q11EdgeS003G027082F04U_exact]
  exact q11EdgeS003G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
