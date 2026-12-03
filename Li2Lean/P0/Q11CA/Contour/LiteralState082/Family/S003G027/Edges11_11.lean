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
def q11EdgeS003G027082F02U : Rat := ((621824422336621229 : Rat) / 128627722502605000)
def q11EdgeS003G027082F02LogArgument : Rat := ((389043629661261546487523127813470441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082F02AtanArgument : Rat := ((621824422336621229 : Rat) / 48764920250000000)
theorem q11EdgeS003G027082F02U_exact : q11EdgeS003G027082X + frequencyEdge 2 = q11EdgeS003G027082F02U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 2 + (5 : Int) * 128627722502605000) * (128627722502605000 : Int) = (621824422336621229 : Int) * 128627722502605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G027082X + frequencyEdge 2) = N3.frac (621824422336621229) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082F02U = N3.frac (621824422336621229) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (621824422336621229 : Int) * 128627722502605000 = (621824422336621229 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X + frequencyEdge 2) = q11EdgeS003G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082F02LogArgument_exact : q11EdgeS003G027082F02U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082F02LogArgument := by
  have hBridge1 : q11EdgeS003G027082F02U = N3.frac (621824422336621229) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (621824422336621229 : Int) * (621824422336621229 : Int) * (16545090996207156684231786025000000 : Int) = (386665612214272686425023127813470441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082F02U * q11EdgeS003G027082F02U) = N3.frac (386665612214272686425023127813470441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02U ^ 2) = (q11EdgeS003G027082F02U * q11EdgeS003G027082F02U) := pow_two q11EdgeS003G027082F02U
  have hBridge8 : (q11EdgeS003G027082F02U ^ 2) = N3.frac (386665612214272686425023127813470441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((386665612214272686425023127813470441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082F02U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082F02LogArgument = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 = (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082F02U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082F02AtanArgument_exact : q11EdgeS003G027082F02U / q11EdgeS003G027082Y = q11EdgeS003G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G027082F02U = N3.frac (621824422336621229) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (621824422336621229 : Int) * 25725544500521 * (48764920250000000 : Int) = (621824422336621229 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082F02U / q11EdgeS003G027082Y) = N3.frac (621824422336621229) (48764920250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082F02AtanArgument = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hInt10 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (621824422336621229 : Int) * 48764920250000000 = (621824422336621229 : Int) * 48764920250000000 := rfl
  have hBridge13 : (q11EdgeS003G027082F02U / q11EdgeS003G027082Y) = q11EdgeS003G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082F02LogK : Int := 5
def q11EdgeS003G027082F02LogDown : Rat := ((403969894513 : Rat) / 549755813888)
def q11EdgeS003G027082F02LogUp : Rat := ((807939789027 : Rat) / 1099511627776)
def q11EdgeS003G027082F02LogY : Rat := ((-145785919375 : Rat) / 953725708401)
theorem q11EdgeS003G027082F02LogK_exact : logRed q11EdgeS003G027082F02LogArgument = q11EdgeS003G027082F02LogK := by
  have hBridge1 : q11EdgeS003G027082F02LogArgument = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4535718084569055918727500226300839 : Int) * 389043629661261546487523127813470441 + (106653522011180867413934520668676172 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082F02LogArgument.num = (389043629661261546487523127813470441 : Int) ∧ q11EdgeS003G027082F02LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (-4535718084569055918727500226300839) (106653522011180867413934520668676172) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 389043629661261546487523127813470441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (389043629661261546487523127813470441 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 389043629661261546487523127813470441 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389043629661261546487523127813470441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082F02LogArgument / pow2z (5 : Int)) = N3.frac (389043629661261546487523127813470441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (529442911878629013895417152800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529442911878629013895417152799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (389043629661261546487523127813470441 : Int) * 3 ≤ (4 : Int) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 950640758530731416119099227759588677 rfl
  have hBridge42 : (q11EdgeS003G027082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (529442911878629013895417152800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529442911878629013895417152799999999 rfl
  have hInt45 : (2 : Int) * 529442911878629013895417152800000000 ≤ (389043629661261546487523127813470441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108245065226526611671735077840411323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 113 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 389043629661261546487523127813470441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G027082F02LogDown_exact : rdn (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK) = q11EdgeS003G027082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogArgument = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389043629661261546487523127813470441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK) = N3.frac (389043629661261546487523127813470441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529442911878629013895417152800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (807939789026 : Int) * 529442911878629013895417152800000000 ≤ (389043629661261546487523127813470441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206363663385892675142179110770569216 rfl
  have hInt18 : (389043629661261546487523127813470441 : Int) * 1099511627776 < ((807939789026 : Int)+1) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323079248492736338753238042029430783 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK)) = N3.frac (807939789026) 1099511627776 := root129_rdn_cert (807939789026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F02LogDown = N3.frac (403969894513) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (807939789026 : Int) * 549755813888 = (403969894513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK)) = q11EdgeS003G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F02LogUp_exact : rup (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK) = q11EdgeS003G027082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogArgument = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := rfl
  have hInt10 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (529442911878629013895417152800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389043629661261546487523127813470441 : Int) * 1 * (529442911878629013895417152800000000 : Int) = (389043629661261546487523127813470441 : Int) * 16545090996207156684231786025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK) = N3.frac (389043629661261546487523127813470441) (529442911878629013895417152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529442911878629013895417152800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((807939789027 : Int)-1) * 529442911878629013895417152800000000 < (389043629661261546487523127813470441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206363663385892675142179110770569215 rfl
  have hInt18 : (389043629661261546487523127813470441 : Int) * 1099511627776 ≤ (807939789027 : Int) * 529442911878629013895417152800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323079248492736338753238042029430784 rfl
  have hBridge19 : (rup (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK)) = N3.frac (807939789027) 1099511627776 := root129_rup_cert (807939789027 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082F02LogUp = N3.frac (807939789027) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (807939789027 : Int) * 1099511627776 = (807939789027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082F02LogArgument / pow2z q11EdgeS003G027082F02LogK)) = q11EdgeS003G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082F02LogY_exact : logCoordinate q11EdgeS003G027082F02LogDown = q11EdgeS003G027082F02LogY := by
  have hBridge1 : q11EdgeS003G027082F02LogDown = N3.frac (403969894513) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((403969894513 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-145785919375 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082F02LogDown - (1 : Rat)) = N3.frac (-145785919375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((403969894513 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (953725708401 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082F02LogDown + (1 : Rat)) = N3.frac (953725708401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-145785919375 : Int) * 549755813888 * (953725708401 : Int) = (-145785919375 : Int) * 549755813888 * (953725708401 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082F02LogDown - (1 : Rat)) / (q11EdgeS003G027082F02LogDown + (1 : Rat))) = N3.frac (-145785919375) (953725708401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082F02LogDown = ((q11EdgeS003G027082F02LogDown - (1 : Rat)) / (q11EdgeS003G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082F02LogDown = N3.frac (-145785919375) (953725708401) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt23 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-145785919375 : Int) * 953725708401 = (-145785919375 : Int) * 953725708401 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082F02LogDown = q11EdgeS003G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082F02LogH0 : Rat := ((5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828 : Rat) / 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453)
def q11EdgeS003G027082F02LogH1 : Rat := ((1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351 : Rat) / 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053)
def q11EdgeS003G027082F02LogH2 : Rat := ((6548015892358212787360896250767412353722280315781476069083679502940722528 : Rat) / 32192830075905544107554981357366863632806038941714477915123980570963378265)
def q11EdgeS003G027082F02LogH3 : Rat := ((1029945191175366810831344984845874125489943479679 : Rat) / 7078515279439766509837478352755790983295696545253)
def q11EdgeS003G027082F02LogH4 : Rat := ((125886442026012445743956 : Rat) / 1111724443946098011304979)
def q11EdgeS003G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F02LogP1 : Rat := ((21253534288014000390625 : Rat) / 909592726864989281976801)
def q11EdgeS003G027082F02LogP2 : Rat := ((451712719731786782508387858510937652587890625 : Rat) / 827358928765686994656328638633793751294302193601)
def q11EdgeS003G027082F02LogP3 : Rat := ((9600491777151588700073746158649435369665125690002501010894775390625 : Rat) / 752559664112077654462324239522861747260400910325792990223677467892650401)
def q11EdgeS003G027082F02LogP4 : Rat := ((204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625 : Rat) / 684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201)
def q11EdgeS003G027082F02LogP5 : Rat := ((4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625 : Rat) / 622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001)
def q11EdgeS003G027082F02LogP6 : Rat := ((92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625 : Rat) / 566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801)
theorem q11EdgeS003G027082F02LogH6_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 6 0 = q11EdgeS003G027082F02LogH6 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082F02LogH5_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 5 1 = q11EdgeS003G027082F02LogH5 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 909592726864989281976801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH6)) = q11EdgeS003G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 5 0 q11EdgeS003G027082F02LogH6 q11EdgeS003G027082F02LogH5 q11EdgeS003G027082F02LogH6_exact hBridge32
theorem q11EdgeS003G027082F02LogH4_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 4 2 = q11EdgeS003G027082F02LogH4 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH4 = N3.frac (125886442026012445743956) (1111724443946098011304979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10005519995514882101744811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (1 : Int) * (10005519995514882101744811 : Int) = (21253534288014000390625 : Int) * 909592726864989281976801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH5) = N3.frac (21253534288014000390625) (10005519995514882101744811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10005519995514882101744811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1111724443946098011304979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10005519995514882101744811 + (21253534288014000390625 : Int) * 9) * (1111724443946098011304979 : Int) = (125886442026012445743956 : Int) * 9 * 10005519995514882101744811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH5)) = N3.frac (125886442026012445743956) (1111724443946098011304979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1111724443946098011304979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1111724443946098011304979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125886442026012445743956 : Int) * 1111724443946098011304979 = (125886442026012445743956 : Int) * 1111724443946098011304979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH5)) = q11EdgeS003G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 4 1 q11EdgeS003G027082F02LogH5 q11EdgeS003G027082F02LogH4 q11EdgeS003G027082F02LogH5_exact hBridge32
theorem q11EdgeS003G027082F02LogH3_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 3 3 = q11EdgeS003G027082F02LogH3 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH3 = N3.frac (1029945191175366810831344984845874125489943479679) (7078515279439766509837478352755790983295696545253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH4 = N3.frac (125886442026012445743956) (1111724443946098011304979) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1111724443946098011304979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1011216468491395215691068336107970140470813792179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (125886442026012445743956 : Int) * (1011216468491395215691068336107970140470813792179 : Int) = (2675531811995942162896664105414855002732812500 : Int) * 909592726864989281976801 * 1111724443946098011304979 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH4) = N3.frac (2675531811995942162896664105414855002732812500) (1011216468491395215691068336107970140470813792179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1011216468491395215691068336107970140470813792179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7078515279439766509837478352755790983295696545253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1011216468491395215691068336107970140470813792179 + (2675531811995942162896664105414855002732812500 : Int) * 7) * (7078515279439766509837478352755790983295696545253 : Int) = (1029945191175366810831344984845874125489943479679 : Int) * 7 * 1011216468491395215691068336107970140470813792179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH4)) = N3.frac (1029945191175366810831344984845874125489943479679) (7078515279439766509837478352755790983295696545253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7078515279439766509837478352755790983295696545253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7078515279439766509837478352755790983295696545253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1029945191175366810831344984845874125489943479679 : Int) * 7078515279439766509837478352755790983295696545253 = (1029945191175366810831344984845874125489943479679 : Int) * 7078515279439766509837478352755790983295696545253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH4)) = q11EdgeS003G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 3 2 q11EdgeS003G027082F02LogH4 q11EdgeS003G027082F02LogH3 q11EdgeS003G027082F02LogH4_exact hBridge32
theorem q11EdgeS003G027082F02LogH2_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 2 4 = q11EdgeS003G027082F02LogH2 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH2 = N3.frac (6548015892358212787360896250767412353722280315781476069083679502940722528) (32192830075905544107554981357366863632806038941714477915123980570963378265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH3 = N3.frac (1029945191175366810831344984845874125489943479679) (7078515279439766509837478352755790983295696545253) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7078515279439766509837478352755790983295696545253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6438566015181108821510996271473372726561207788342895583024796114192675653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (1029945191175366810831344984845874125489943479679 : Int) * (6438566015181108821510996271473372726561207788342895583024796114192675653 : Int) = (21889975435420793169979995858807925432214505487716097211776677749609375 : Int) * 909592726864989281976801 * 7078515279439766509837478352755790983295696545253 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH3) = N3.frac (21889975435420793169979995858807925432214505487716097211776677749609375) (6438566015181108821510996271473372726561207788342895583024796114192675653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6438566015181108821510996271473372726561207788342895583024796114192675653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32192830075905544107554981357366863632806038941714477915123980570963378265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6438566015181108821510996271473372726561207788342895583024796114192675653 + (21889975435420793169979995858807925432214505487716097211776677749609375 : Int) * 5) * (32192830075905544107554981357366863632806038941714477915123980570963378265 : Int) = (6548015892358212787360896250767412353722280315781476069083679502940722528 : Int) * 5 * 6438566015181108821510996271473372726561207788342895583024796114192675653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH3)) = N3.frac (6548015892358212787360896250767412353722280315781476069083679502940722528) (32192830075905544107554981357366863632806038941714477915123980570963378265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32192830075905544107554981357366863632806038941714477915123980570963378265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32192830075905544107554981357366863632806038941714477915123980570963378265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6548015892358212787360896250767412353722280315781476069083679502940722528 : Int) * 32192830075905544107554981357366863632806038941714477915123980570963378265 = (6548015892358212787360896250767412353722280315781476069083679502940722528 : Int) * 32192830075905544107554981357366863632806038941714477915123980570963378265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH3)) = q11EdgeS003G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 2 3 q11EdgeS003G027082F02LogH3 q11EdgeS003G027082F02LogH2 q11EdgeS003G027082F02LogH3_exact hBridge32
theorem q11EdgeS003G027082F02LogH1_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 1 5 = q11EdgeS003G027082F02LogH1 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH1 = N3.frac (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351) (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH2 = N3.frac (6548015892358212787360896250767412353722280315781476069083679502940722528) (32192830075905544107554981357366863632806038941714477915123980570963378265) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32192830075905544107554981357366863632806038941714477915123980570963378265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (6548015892358212787360896250767412353722280315781476069083679502940722528 : Int) * (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) = (27833696057339173486977316885509153476646422169996326349341625614811940815839103203122347500000 : Int) * 909592726864989281976801 * 32192830075905544107554981357366863632806038941714477915123980570963378265 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH2) = N3.frac (27833696057339173486977316885509153476646422169996326349341625614811940815839103203122347500000) (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 + (27833696057339173486977316885509153476646422169996326349341625614811940815839103203122347500000 : Int) * 3) * (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) = (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351 : Int) * 3 * 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH2)) = N3.frac (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351) (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351 : Int) * 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 = (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351 : Int) * 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH2)) = q11EdgeS003G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 1 4 q11EdgeS003G027082F02LogH2 q11EdgeS003G027082F02LogH1 q11EdgeS003G027082F02LogH2_exact hBridge32
theorem q11EdgeS003G027082F02LogH0_exact : hsum (q11EdgeS003G027082F02LogY ^ 2) 0 6 = q11EdgeS003G027082F02LogH0 := by
  have hBridge1 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt2 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge6 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge8 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082F02LogH0 = N3.frac (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828) (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082F02LogH1 = N3.frac (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351) (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053) := rfl
  have hInt19 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21253534288014000390625 : Int) * (1979991302340283423851168871566101623870999006308628358384314753542327301091645888434520768675351 : Int) * (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) = (42081813034258709044125721065315537927499522547637001935867493532121455653492338904884194831251947279431218177808984375 : Int) * 909592726864989281976801 * 5856472818848832751092574664041777411183057752415896096104919383782546080827420355694195263526053 := rfl
  have hBridge23 : ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH1) = N3.frac (42081813034258709044125721065315537927499522547637001935867493532121455653492338904884194831251947279431218177808984375) (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 + (42081813034258709044125721065315537927499522547637001935867493532121455653492338904884194831251947279431218177808984375 : Int) * 1) * (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) = (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828 : Int) * 1 * 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH1)) = N3.frac (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828) (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828 : Int) * 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 = (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828 : Int) * 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082F02LogY ^ 2) * q11EdgeS003G027082F02LogH1)) = q11EdgeS003G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 0 5 q11EdgeS003G027082F02LogH1 q11EdgeS003G027082F02LogH0 q11EdgeS003G027082F02LogH1_exact hBridge32
theorem q11EdgeS003G027082F02LogP0_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F02LogP0 := by
  have hBridge1 : q11EdgeS003G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F02LogP1_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F02LogP1 := by
  have hBridge1 : q11EdgeS003G027082F02LogP1 = N3.frac (21253534288014000390625) (909592726864989281976801) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21253534288014000390625 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 1 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP0 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21253534288014000390625 : Int) * 909592726864989281976801 = (21253534288014000390625 : Int) * 909592726864989281976801 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP0 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 0 q11EdgeS003G027082F02LogP0 q11EdgeS003G027082F02LogP1 q11EdgeS003G027082F02LogP0_exact hBridge19
theorem q11EdgeS003G027082F02LogP2_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F02LogP2 := by
  have hBridge1 : q11EdgeS003G027082F02LogP2 = N3.frac (451712719731786782508387858510937652587890625) (827358928765686994656328638633793751294302193601) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP1 = N3.frac (21253534288014000390625) (909592726864989281976801) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (827358928765686994656328638633793751294302193601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21253534288014000390625 : Int) * (21253534288014000390625 : Int) * (827358928765686994656328638633793751294302193601 : Int) = (451712719731786782508387858510937652587890625 : Int) * 909592726864989281976801 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP1 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (451712719731786782508387858510937652587890625) (827358928765686994656328638633793751294302193601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (827358928765686994656328638633793751294302193601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (827358928765686994656328638633793751294302193601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451712719731786782508387858510937652587890625 : Int) * 827358928765686994656328638633793751294302193601 = (451712719731786782508387858510937652587890625 : Int) * 827358928765686994656328638633793751294302193601 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP1 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 1 q11EdgeS003G027082F02LogP1 q11EdgeS003G027082F02LogP2 q11EdgeS003G027082F02LogP1_exact hBridge19
theorem q11EdgeS003G027082F02LogP3_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F02LogP3 := by
  have hBridge1 : q11EdgeS003G027082F02LogP3 = N3.frac (9600491777151588700073746158649435369665125690002501010894775390625) (752559664112077654462324239522861747260400910325792990223677467892650401) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP2 = N3.frac (451712719731786782508387858510937652587890625) (827358928765686994656328638633793751294302193601) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (827358928765686994656328638633793751294302193601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (752559664112077654462324239522861747260400910325792990223677467892650401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451712719731786782508387858510937652587890625 : Int) * (21253534288014000390625 : Int) * (752559664112077654462324239522861747260400910325792990223677467892650401 : Int) = (9600491777151588700073746158649435369665125690002501010894775390625 : Int) * 827358928765686994656328638633793751294302193601 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP2 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (9600491777151588700073746158649435369665125690002501010894775390625) (752559664112077654462324239522861747260400910325792990223677467892650401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752559664112077654462324239522861747260400910325792990223677467892650401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (752559664112077654462324239522861747260400910325792990223677467892650401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9600491777151588700073746158649435369665125690002501010894775390625 : Int) * 752559664112077654462324239522861747260400910325792990223677467892650401 = (9600491777151588700073746158649435369665125690002501010894775390625 : Int) * 752559664112077654462324239522861747260400910325792990223677467892650401 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP2 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 2 q11EdgeS003G027082F02LogP2 q11EdgeS003G027082F02LogP3 q11EdgeS003G027082F02LogP2_exact hBridge19
theorem q11EdgeS003G027082F02LogP4_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F02LogP4 := by
  have hBridge1 : q11EdgeS003G027082F02LogP4 = N3.frac (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625) (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP3 = N3.frac (9600491777151588700073746158649435369665125690002501010894775390625) (752559664112077654462324239522861747260400910325792990223677467892650401) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (752559664112077654462324239522861747260400910325792990223677467892650401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9600491777151588700073746158649435369665125690002501010894775390625 : Int) * (21253534288014000390625 : Int) * (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 : Int) = (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625 : Int) * 752559664112077654462324239522861747260400910325792990223677467892650401 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP3 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625) (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625 : Int) * 684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 = (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625 : Int) * 684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP3 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 3 q11EdgeS003G027082F02LogP3 q11EdgeS003G027082F02LogP4 q11EdgeS003G027082F02LogP3_exact hBridge19
theorem q11EdgeS003G027082F02LogP5_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F02LogP5 := by
  have hBridge1 : q11EdgeS003G027082F02LogP5 = N3.frac (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625) (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP4 = N3.frac (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625) (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204044381167487756045762934803104430813545889247908817075906527996086515486240386962890625 : Int) * (21253534288014000390625 : Int) * (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 : Int) = (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625 : Int) * 684522797008305126751080155537350606501915841191468374869406161740817074382425755860360485347201 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP4 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625) (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625 : Int) * 622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 = (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625 : Int) * 622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP4 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 4 q11EdgeS003G027082F02LogP4 q11EdgeS003G027082F02LogP5 q11EdgeS003G027082F02LogP4_exact hBridge19
theorem q11EdgeS003G027082F02LogP6_exact : (q11EdgeS003G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F02LogP6 := by
  have hBridge1 : q11EdgeS003G027082F02LogP6 = N3.frac (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625) (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801) := rfl
  have hBridge2 : q11EdgeS003G027082F02LogP5 = N3.frac (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625) (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001) := rfl
  have hBridge3 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hInt4 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge8 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge10 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge9.trans hBridge8
  have hInt11 : (622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4336664251419799194979983054091833935603811161485938505011133002351301048369185766214286559261381626129150390625 : Int) * (21253534288014000390625 : Int) * (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 : Int) = (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625 : Int) * 622636957532033787562255877377262878813033870983976525416649353163220312936825287482805601881006227431368410800112284001 * 909592726864989281976801 := rfl
  have hBridge15 : (q11EdgeS003G027082F02LogP5 * (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625) (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625 : Int) * 566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 = (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625 : Int) * 566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 := rfl
  have hBridge19 : (q11EdgeS003G027082F02LogP5 * (q11EdgeS003G027082F02LogY ^ 2)) = q11EdgeS003G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02LogY ^ 2) 5 q11EdgeS003G027082F02LogP5 q11EdgeS003G027082F02LogP6 q11EdgeS003G027082F02LogP5_exact hBridge19
def q11EdgeS003G027082F02LogPositive : QI := ⟨((3471820174827 : Rat) / 1099511627776), ((3471820174941 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F02LogPositive_exact : logPos q11EdgeS003G027082F02LogArgument q11EdgeS003G027082F02LogK = q11EdgeS003G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082F02LogArgument q11EdgeS003G027082F02LogK q11EdgeS003G027082F02LogDown q11EdgeS003G027082F02LogUp q11EdgeS003G027082F02LogY q11EdgeS003G027082F02LogH0 q11EdgeS003G027082F02LogP6 q11EdgeS003G027082F02LogPositive
    q11EdgeS003G027082F02LogDown_exact q11EdgeS003G027082F02LogUp_exact q11EdgeS003G027082F02LogY_exact q11EdgeS003G027082F02LogH0_exact q11EdgeS003G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02LogDown = N3.frac (403969894513) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082F02LogUp = N3.frac (807939789027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F02LogY = N3.frac (-145785919375) (953725708401) := rfl
  have hBridge7 : q11EdgeS003G027082F02LogH0 = N3.frac (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828) (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453) := rfl
  have hBridge8 : q11EdgeS003G027082F02LogP6 = N3.frac (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625) (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (403969894513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403969894512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (953725708401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953725708400 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-145785919375 : Int) * 1 < (0 : Int) * 953725708401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145785919374 rfl
  have hBridge16 : q11EdgeS003G027082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082F02LogY) = N3.frac (145785919375) (953725708401) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145785919375) (953725708401))
  have hInt18 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-145785919375 : Int) * (5369086894141658891521203783070786834439011529854991719389423070595228577446330909591109899813194115303360955023214080828 : Int) * (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) = (-782737269066705042988062085821702719363337208246135228244199055997560926651286741375219962070930644854840233855537289240955541242500 : Int) * 953725708401 * 5327005081107400182477078062005471296511512007307354717453555577063107121792838570686225704981942168023929736845405096453 := rfl
  have hBridge22 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0) = N3.frac (-782737269066705042988062085821702719363337208246135228244199055997560926651286741375219962070930644854840233855537289240955541242500) (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-782737269066705042988062085821702719363337208246135228244199055997560926651286741375219962070930644854840233855537289240955541242500 : Int) * (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) = (-1565474538133410085976124171643405438726674416492270456488398111995121853302573482750439924141861289709680467711074578481911082485000 : Int) * 1 * 5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) = N3.frac (-1565474538133410085976124171643405438726674416492270456488398111995121853302573482750439924141861289709680467711074578481911082485000) (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540138785875146366271608502450792632176192054111580875107871196768173298961088560978022353317106823417992408878733414367627508310765638311737527734561889201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145785919375 : Int) * (92169442363155269866111217713388531552970750683839583497613113181716645834931583423031031962659508284474441097700037062168121337890625 : Int) * (540138785875146366271608502450792632176192054111580875107871196768173298961088560978022353317106823417992408878733414367627508310765638311737527734561889201 : Int) = (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 953725708401 * 566346048048483139980711061338536862193337009609111568852265286381915290808057497978225094282389377104590189635312575975845631021253272405460801 := rfl
  have hBridge32 : ((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) = N3.frac (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375) (540138785875146366271608502450792632176192054111580875107871196768173298961088560978022353317106823417992408878733414367627508310765638311737527734561889201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (953725708401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-145785919375 : Int) * (-145785919375 : Int) * (909592726864989281976801 : Int) = (21253534288014000390625 : Int) * 953725708401 * 953725708401 := rfl
  have hBridge37 : (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) = N3.frac (21253534288014000390625) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082F02LogY ^ 2) = (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogY) := pow_two q11EdgeS003G027082F02LogY
  have hBridge39 : (q11EdgeS003G027082F02LogY ^ 2) = N3.frac (21253534288014000390625) (909592726864989281976801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 909592726864989281976801 - (21253534288014000390625 : Int) * 1) * (909592726864989281976801 : Int) = (888339192576975281586176 : Int) * 1 * 909592726864989281976801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2)) = N3.frac (888339192576975281586176) (909592726864989281976801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (540138785875146366271608502450792632176192054111580875107871196768173298961088560978022353317106823417992408878733414367627508310765638311737527734561889201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909592726864989281976801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (527517908567287648922846205768711121255352609788825249499002861490000099139281343384997193151476831347456889831305566690046492048223146178432127529780248576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (888339192576975281586176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 909592726864989281976801 * (527517908567287648922846205768711121255352609788825249499002861490000099139281343384997193151476831347456889831305566690046492048223146178432127529780248576 : Int) = (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 540138785875146366271608502450792632176192054111580875107871196768173298961088560978022353317106823417992408878733414367627508310765638311737527734561889201 * (888339192576975281586176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))) = N3.frac (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375) (527517908567287648922846205768711121255352609788825249499002861490000099139281343384997193151476831347456889831305566690046492048223146178432127529780248576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (527517908567287648922846205768711121255352609788825249499002861490000099139281343384997193151476831347456889831305566690046492048223146178432127529780248576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * (263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 : Int) = (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 1 * 527517908567287648922846205768711121255352609788825249499002861490000099139281343384997193151476831347456889831305566690046492048223146178432127529780248576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2)))) = N3.frac (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375) (263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G027082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G027082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((807939789027 : Int) * 549755813888 - (403969894513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (807939789026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (403969894513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (807939789026 : Int) = (1 : Int) * 1099511627776 * (403969894513 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) / q11EdgeS003G027082F02LogDown) = N3.frac (1) (807939789026) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1565474538133410085976124171643405438726674416492270456488398111995121853302573482750439924141861289709680467711074578481911082485000 : Int) * 263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 - (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653) * (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) = (-6258025743458260204738784113408225111406536671133289792361937489489744950908611592042819236796263088205911146363563999034689453197245397319736301611786791875 : Int) * 5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 * 263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) = N3.frac (-6258025743458260204738784113408225111406536671133289792361937489489744950908611592042819236796263088205911146363563999034689453197245397319736301611786791875) (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6258025743458260204738784113408225111406536671133289792361937489489744950908611592042819236796263088205911146363563999034689453197245397319736301611786791875 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) * (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Int) = (6115830214268057053335138924964528601615600969974780355566264320000359832906780042442233634658780080685129874072543809774624712381558861211840605147439950944122363452808621 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogK : Rat) * L2.lo)) = N3.frac (6115830214268057053335138924964528601615600969974780355566264320000359832906780042442233634658780080685129874072543809774624712381558861211840605147439950944122363452808621) (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1565474538133410085976124171643405438726674416492270456488398111995121853302573482750439924141861289709680467711074578481911082485000 : Int) * 263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 + (13437006893193663643307257030347132319031037400927463635216605823252492653786765379551088543831327085337535434117484101079753600060939788818359375 : Int) * 5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653) * (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) = (-6258025741388961143186959912338907528733078294002510032619108089666387654127727723359657368345395452455886775221583542180596901630963342910351574133759448125 : Int) * 5080501694634881700596347941630744315003313709220824366440781491550736186814023150996356923176878429111436158592733486636453157401653 * 263758954283643824461423102884355560627676304894412624749501430745000049569640671692498596575738415673728444915652783345023246024111573089216063764890124288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) = N3.frac (-6258025741388961143186959912338907528733078294002510032619108089666387654127727723359657368345395452455886775221583542180596901630963342910351574133759448125) (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (807939789026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6258025741388961143186959912338907528733078294002510032619108089666387654127727723359657368345395452455886775221583542180596901630963342910351574133759448125 : Int) * 807939789026 + (1 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) * (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) = (-6258025741363823825090119648648154043554573503772789150620440947437369070083947549251009716145786363790070340599169045698455597646946885416299176086775436349 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 * 807939789026 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) / q11EdgeS003G027082F02LogDown)) = N3.frac (-6258025741363823825090119648648154043554573503772789150620440947437369070083947549251009716145786363790070340599169045698455597646946885416299176086775436349) (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6258025741363823825090119648648154043554573503772789150620440947437369070083947549251009716145786363790070340599169045698455597646946885416299176086775436349 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176) * (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Int) = (6115830214467798071606605338668377816195146092309353865982595794250840936932928084513445882481998272119747180347535249915407956213462779811090547473441529386252279124107859 : Int) * 20309439479840574483529578922095378168331075476869772105711610167365003816862331720322391936331858006877090258505264317566789943856591127869636909896539570176 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) / q11EdgeS003G027082F02LogDown)) + ((q11EdgeS003G027082F02LogK : Rat) * L2.hi)) = N3.frac (6115830214467798071606605338668377816195146092309353865982595794250840936932928084513445882481998272119747180347535249915407956213462779811090547473441529386252279124107859) (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3471820174827 : Int) * 1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 ≤ (6115830214268057053335138924964528601615600969974780355566264320000359832906780042442233634658780080685129874072543809774624712381558861211840605147439950944122363452808621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91308400517720315418461442855109816383661255494549622974949995935384232495450709876786665282098489164684150673378954722347220267575577797099036065452659721898634715856896 rfl
  have hInt115 : (6115830214268057053335138924964528601615600969974780355566264320000359832906780042442233634658780080685129874072543809774624712381558861211840605147439950944122363452808621 : Int) * 1099511627776 < ((3471820174827 : Int)+1) * 1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845550680735386229412774339968012033470910609288715691671924447821196484292109917137601603792518706620560815691029950074900661035886558268349430225644940278101365284143103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogK : Rat) * L2.lo))) = N3.frac (3471820174827) 1099511627776 := root129_rdn_cert (3471820174827 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3471820174941 : Int)-1) * 1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 < (6115830214467798071606605338668377816195146092309353865982595794250840936932928084513445882481998272119747180347535249915407956213462779811090547473441529386252279124107859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843804352212475135521101103057109674545014255576679775406446090361384240375008970945458610941210463468180381154223741835525893270660101937537507623037655937735572884291583 rfl
  have hInt119 : (6115830214467798071606605338668377816195146092309353865982595794250840936932928084513445882481998272119747180347535249915407956213462779811090547473441529386252279124107859 : Int) * 1099511627776 ≤ (3471820174941 : Int) * 1936859081253106544831235782823121849854571864783265314646874443756580716787560627014388269074617195785244966364408904797247881303462136065448466291097600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1093054729040631409310134679766012175309557609206585539240428353395196476412551656068929658133406732317064585210185162961721988032802034127910958668059944062264427115708416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) / q11EdgeS003G027082F02LogDown)) + ((q11EdgeS003G027082F02LogK : Rat) * L2.hi))) = N3.frac (3471820174941) 1099511627776 := root129_rup_cert (3471820174941 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082F02LogPositive.lo = N3.frac (3471820174827) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082F02LogPositive.hi = N3.frac (3471820174941) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3471820174827 : Int) * 1099511627776 = (3471820174827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogK : Rat) * L2.lo))) = q11EdgeS003G027082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3471820174941 : Int) * 1099511627776 = (3471820174941 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082F02LogY * q11EdgeS003G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082F02LogY) * q11EdgeS003G027082F02LogP6) / ((1 : Rat) - (q11EdgeS003G027082F02LogY ^ 2))))) + ((q11EdgeS003G027082F02LogUp - q11EdgeS003G027082F02LogDown) / q11EdgeS003G027082F02LogDown)) + ((q11EdgeS003G027082F02LogK : Rat) * L2.hi))) = q11EdgeS003G027082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082F02LogValue : QI := ⟨((3471820174827 : Rat) / 1099511627776), ((3471820174941 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082F02LogValue_exact : logI q11EdgeS003G027082F02LogArgument = q11EdgeS003G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082F02LogArgument q11EdgeS003G027082F02LogK q11EdgeS003G027082F02LogPositive q11EdgeS003G027082F02LogValue q11EdgeS003G027082F02LogK_exact q11EdgeS003G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02LogArgument = N3.frac (389043629661261546487523127813470441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (389043629661261546487523127813470441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389043629661261546487523127813470440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F02LogPositive.lo = N3.frac (3471820174827) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082F02LogPositive.hi = N3.frac (3471820174941) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082F02LogValue.lo = N3.frac (3471820174827) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082F02LogValue.hi = N3.frac (3471820174941) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3471820174827 : Int) * 1099511627776 = (3471820174827 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082F02LogPositive.lo = q11EdgeS003G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3471820174941 : Int) * 1099511627776 = (3471820174941 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082F02LogPositive.hi = q11EdgeS003G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082F02AtanMagnitude : Rat := ((621824422336621229 : Rat) / 48764920250000000)
def q11EdgeS003G027082F02AtanReduced : Rat := ((48764920250000000 : Rat) / 621824422336621229)
def q11EdgeS003G027082F02AtanRatio : Rat := ((48764920250000000 : Rat) / 621824422336621229)
def q11EdgeS003G027082F02AtanDown : Rat := ((10525667 : Rat) / 134217728)
def q11EdgeS003G027082F02AtanUp : Rat := ((86226264065 : Rat) / 1099511627776)
def q11EdgeS003G027082F02AtanIndex : Nat := 0
theorem q11EdgeS003G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082F02AtanArgument = q11EdgeS003G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082F02AtanArgument = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (0 : Int) * 48764920250000000 ≤ (621824422336621229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621824422336621229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082F02AtanMagnitude = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (621824422336621229 : Int) * 48764920250000000 = (621824422336621229 : Int) * 48764920250000000 := rfl
  have hBridge11 : q11EdgeS003G027082F02AtanArgument = q11EdgeS003G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082F02AtanMagnitude = q11EdgeS003G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G027082F02AtanMagnitude = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt5 : (1 : Int) * 48764920250000000 < (621824422336621229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573059502086621228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48764920250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48764920250000000 * (621824422336621229 : Int) = (48764920250000000 : Int) * 1 * (621824422336621229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082F02AtanMagnitude) = N3.frac (48764920250000000) (621824422336621229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082F02AtanReduced = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hInt14 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48764920250000000 : Int) * 621824422336621229 = (48764920250000000 : Int) * 621824422336621229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082F02AtanMagnitude) = q11EdgeS003G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082F02AtanIndex_exact : atIdx q11EdgeS003G027082F02AtanReduced = q11EdgeS003G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G027082F02AtanReduced = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (621824422336621229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621824422336621228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48764920250000000 : Int) * 8 < (1 : Int) * 621824422336621229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231705060336621228 rfl
  have hBridge13 : q11EdgeS003G027082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G027082F02AtanIndex]
theorem q11EdgeS003G027082F02AtanRatio_exact : (q11EdgeS003G027082F02AtanReduced - (q11EdgeS003G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082F02AtanReduced * ((q11EdgeS003G027082F02AtanIndex : Rat) / 4)) = q11EdgeS003G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G027082F02AtanReduced = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G027082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G027082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G027082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48764920250000000 : Int) * 1 - (0 : Int) * 621824422336621229) * (621824422336621229 : Int) = (48764920250000000 : Int) * 621824422336621229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G027082F02AtanReduced - ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (48764920250000000) (621824422336621229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764920250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 621824422336621229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G027082F02AtanReduced * ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082F02AtanReduced * ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48764920250000000 : Int) * 1 * (621824422336621229 : Int) = (48764920250000000 : Int) * 621824422336621229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F02AtanReduced - ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F02AtanReduced * ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48764920250000000) (621824422336621229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082F02AtanRatio = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hInt35 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (621824422336621229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48764920250000000 : Int) * 621824422336621229 = (48764920250000000 : Int) * 621824422336621229 := rfl
  have hBridge38 : ((q11EdgeS003G027082F02AtanReduced - ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082F02AtanReduced * ((q11EdgeS003G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082F02AtanDown_exact : rdn q11EdgeS003G027082F02AtanRatio = q11EdgeS003G027082F02AtanDown := by
  have hBridge1 : q11EdgeS003G027082F02AtanRatio = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hInt2 : 0 < (621824422336621229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86226264064 : Int) * 621824422336621229 ≤ (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602562874697785344 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 < ((86226264064 : Int)+1) * 621824422336621229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19261547638835884 rfl
  have hBridge5 : (rdn q11EdgeS003G027082F02AtanRatio) = N3.frac (86226264064) 1099511627776 := root129_rdn_cert (86226264064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86226264064 : Int) * 134217728 = (10525667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082F02AtanRatio) = q11EdgeS003G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082F02AtanUp_exact : rup q11EdgeS003G027082F02AtanRatio = q11EdgeS003G027082F02AtanUp := by
  have hBridge1 : q11EdgeS003G027082F02AtanRatio = N3.frac (48764920250000000) (621824422336621229) := rfl
  have hInt2 : 0 < (621824422336621229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86226264065 : Int)-1) * 621824422336621229 < (48764920250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602562874697785343 rfl
  have hInt4 : (48764920250000000 : Int) * 1099511627776 ≤ (86226264065 : Int) * 621824422336621229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19261547638835885 rfl
  have hBridge5 : (rup q11EdgeS003G027082F02AtanRatio) = N3.frac (86226264065) 1099511627776 := root129_rup_cert (86226264065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082F02AtanUp = N3.frac (86226264065) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86226264065 : Int) * 1099511627776 = (86226264065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082F02AtanRatio) = q11EdgeS003G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082F02AtanH0 : Rat := ((6560155280821138801206025775026069580930767709833151990225919633494136992573844012877 : Rat) / (3465 * 2 ^ 270))
def q11EdgeS003G027082F02AtanH1 : Rat := ((121188818965585381459552616083327751572376698738647213404652519403547 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G027082F02AtanH2 : Rat := ((4033570355068123642877340200897544739357123326116797 : Rat) / (3465 * 2 ^ 162))
def q11EdgeS003G027082F02AtanH3 : Rat := ((31974432788579371295813225975912815 : Rat) / (693 * 2 ^ 108))
def q11EdgeS003G027082F02AtanH4 : Rat := ((197161276612147823 : Rat) / 1783425452438716416)
def q11EdgeS003G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082F02AtanP1 : Rat := ((110789665794889 : Rat) / 18014398509481984)
def q11EdgeS003G027082F02AtanP2 : Rat := ((12274350046943197676218522321 : Rat) / (1 * 2 ^ 108))
def q11EdgeS003G027082F02AtanP3 : Rat := ((1359871139550316979041660012390277454217369 : Rat) / (1 * 2 ^ 162))
def q11EdgeS003G027082F02AtanP4 : Rat := ((150659669074894478997849446970060773998690403996775227041 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G027082F02AtanP5 : Rat := ((16691534385576132929795073466369847233540258880562405026763994712393449 : Rat) / (1 * 2 ^ 270))
def q11EdgeS003G027082F02AtanP6 : Rat := ((1849249516181877675503691436421380293714363543012366705820868577567246555844301282161 : Rat) / (1 * 2 ^ 324))
theorem q11EdgeS003G027082F02AtanH6_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 6 0 = q11EdgeS003G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082F02AtanH5_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 5 1 = q11EdgeS003G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-110789665794889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18014398509481984 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH6)) = q11EdgeS003G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 5 0 q11EdgeS003G027082F02AtanH6 q11EdgeS003G027082F02AtanH5 q11EdgeS003G027082F02AtanH6_exact hBridge33
theorem q11EdgeS003G027082F02AtanH4_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 4 2 = q11EdgeS003G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH4 = N3.frac (197161276612147823) (1783425452438716416) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198158383604301824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-110789665794889 : Int) * (1 : Int) * (198158383604301824 : Int) = (-110789665794889 : Int) * 18014398509481984 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH5) = N3.frac (-110789665794889) (198158383604301824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198158383604301824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 198158383604301824 + (-110789665794889 : Int) * 9) * (1783425452438716416 : Int) = (197161276612147823 : Int) * 9 * 198158383604301824 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH5)) = N3.frac (197161276612147823) (1783425452438716416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197161276612147823 : Int) * 1783425452438716416 = (197161276612147823 : Int) * 1783425452438716416 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH5)) = q11EdgeS003G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 4 1 q11EdgeS003G027082F02AtanH5 q11EdgeS003G027082F02AtanH4 q11EdgeS003G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c9fef3922bbffb2 : q11EdgeS003G027082F02AtanH3 = N3.frac (31974432788579371295813225975912815) (((693 * 2 ^ 108 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanH3_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 3 3 = q11EdgeS003G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH3 = N3.frac (31974432788579371295813225975912815) (((693 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_4c9fef3922bbffb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH4 = N3.frac (197161276612147823) (1783425452438716416) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((99 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-110789665794889 : Int) * (197161276612147823 : Int) * (((99 * 2 ^ 108 : Nat) : Int) : Int) = (-21843431943553522245602865876647 : Int) * 18014398509481984 * 1783425452438716416 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH4) = N3.frac (-21843431943553522245602865876647) (((99 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 108 : Nat) : Int) + (-21843431943553522245602865876647 : Int) * 7) * (((693 * 2 ^ 108 : Nat) : Int) : Int) = (31974432788579371295813225975912815 : Int) * 7 * ((99 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH4)) = N3.frac (31974432788579371295813225975912815) (((693 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (31974432788579371295813225975912815 : Int) * ((693 * 2 ^ 108 : Nat) : Int) = (31974432788579371295813225975912815 : Int) * ((693 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH4)) = q11EdgeS003G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 3 2 q11EdgeS003G027082F02AtanH4 q11EdgeS003G027082F02AtanH3 q11EdgeS003G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c545605903c8faad : q11EdgeS003G027082F02AtanH2 = N3.frac (4033570355068123642877340200897544739357123326116797) (((3465 * 2 ^ 162 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanH2_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 2 4 = q11EdgeS003G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH2 = N3.frac (4033570355068123642877340200897544739357123326116797) (((3465 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_c545605903c8faad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH3 = N3.frac (31974432788579371295813225975912815) (((693 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_4c9fef3922bbffb2
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((693 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-110789665794889 : Int) * (31974432788579371295813225975912815 : Int) * (((693 * 2 ^ 162 : Nat) : Int) : Int) = (-3542436722627849276654831078398358225824336602535 : Int) * 18014398509481984 * ((693 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH3) = N3.frac (-3542436722627849276654831078398358225824336602535) (((693 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 162 : Nat) : Int) + (-3542436722627849276654831078398358225824336602535 : Int) * 5) * (((3465 * 2 ^ 162 : Nat) : Int) : Int) = (4033570355068123642877340200897544739357123326116797 : Int) * 5 * ((693 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH3)) = N3.frac (4033570355068123642877340200897544739357123326116797) (((3465 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4033570355068123642877340200897544739357123326116797 : Int) * ((3465 * 2 ^ 162 : Nat) : Int) = (4033570355068123642877340200897544739357123326116797 : Int) * ((3465 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH3)) = q11EdgeS003G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 2 3 q11EdgeS003G027082F02AtanH3 q11EdgeS003G027082F02AtanH2 q11EdgeS003G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd596bb3772f120d : q11EdgeS003G027082F02AtanH1 = N3.frac (121188818965585381459552616083327751572376698738647213404652519403547) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanH1_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 1 5 = q11EdgeS003G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH1 = N3.frac (121188818965585381459552616083327751572376698738647213404652519403547) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fd596bb3772f120d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH2 = N3.frac (4033570355068123642877340200897544739357123326116797) (((3465 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_c545605903c8faad
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((3465 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-110789665794889 : Int) * (4033570355068123642877340200897544739357123326116797 : Int) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (-446877911598169176542705891311597755947136448987010094076659650533 : Int) * 18014398509481984 * ((3465 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH2) = N3.frac (-446877911598169176542705891311597755947136448987010094076659650533) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) + (-446877911598169176542705891311597755947136448987010094076659650533 : Int) * 3) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (121188818965585381459552616083327751572376698738647213404652519403547 : Int) * 3 * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH2)) = N3.frac (121188818965585381459552616083327751572376698738647213404652519403547) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (121188818965585381459552616083327751572376698738647213404652519403547 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (121188818965585381459552616083327751572376698738647213404652519403547 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH2)) = q11EdgeS003G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 1 4 q11EdgeS003G027082F02AtanH2 q11EdgeS003G027082F02AtanH1 q11EdgeS003G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f66663b4fd267968 : q11EdgeS003G027082F02AtanH0 = N3.frac (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877) (((3465 * 2 ^ 270 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanH0_exact : hsum (-q11EdgeS003G027082F02AtanDown ^ 2) 0 6 = q11EdgeS003G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge8 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (-110789665794889) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110789665794889) (18014398509481984))
  have hBridge10 : q11EdgeS003G027082F02AtanH0 = N3.frac (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877) (((3465 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_f66663b4fd267968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082F02AtanH1 = N3.frac (121188818965585381459552616083327751572376698738647213404652519403547) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fd596bb3772f120d
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-110789665794889 : Int) * (121188818965585381459552616083327751572376698738647213404652519403547 : Int) * (((3465 * 2 ^ 270 : Nat) : Int) : Int) = (-13426468751274510059536243668747813127767150826675589009949506882135808437921071283 : Int) * 18014398509481984 * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH1) = N3.frac (-13426468751274510059536243668747813127767150826675589009949506882135808437921071283) (((3465 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 270 : Nat) : Int) + (-13426468751274510059536243668747813127767150826675589009949506882135808437921071283 : Int) * 1) * (((3465 * 2 ^ 270 : Nat) : Int) : Int) = (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877 : Int) * 1 * ((3465 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH1)) = N3.frac (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877) (((3465 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877 : Int) * ((3465 * 2 ^ 270 : Nat) : Int) = (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877 : Int) * ((3465 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082F02AtanDown ^ 2)) * q11EdgeS003G027082F02AtanH1)) = q11EdgeS003G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082F02AtanDown ^ 2) 0 5 q11EdgeS003G027082F02AtanH1 q11EdgeS003G027082F02AtanH0 q11EdgeS003G027082F02AtanH1_exact hBridge33
theorem q11EdgeS003G027082F02AtanP0_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082F02AtanP1_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP1 = N3.frac (110789665794889) (18014398509481984) := rfl
  have hBridge2 : q11EdgeS003G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (110789665794889 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 1 * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP0 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110789665794889 : Int) * 18014398509481984 = (110789665794889 : Int) * 18014398509481984 := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP0 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 0 q11EdgeS003G027082F02AtanP0 q11EdgeS003G027082F02AtanP1 q11EdgeS003G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec85926f34719426 : q11EdgeS003G027082F02AtanP2 = N3.frac (12274350046943197676218522321) (((1 * 2 ^ 108 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanP2_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP2 = N3.frac (12274350046943197676218522321) (((1 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_ec85926f34719426
  have hBridge2 : q11EdgeS003G027082F02AtanP1 = N3.frac (110789665794889) (18014398509481984) := rfl
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110789665794889 : Int) * (110789665794889 : Int) * (((1 * 2 ^ 108 : Nat) : Int) : Int) = (12274350046943197676218522321 : Int) * 18014398509481984 * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP1 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (12274350046943197676218522321) (((1 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12274350046943197676218522321 : Int) * ((1 * 2 ^ 108 : Nat) : Int) = (12274350046943197676218522321 : Int) * ((1 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP1 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 1 q11EdgeS003G027082F02AtanP1 q11EdgeS003G027082F02AtanP2 q11EdgeS003G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a35f61c4380ee7d3 : q11EdgeS003G027082F02AtanP3 = N3.frac (1359871139550316979041660012390277454217369) (((1 * 2 ^ 162 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanP3_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP3 = N3.frac (1359871139550316979041660012390277454217369) (((1 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_a35f61c4380ee7d3
  have hBridge2 : q11EdgeS003G027082F02AtanP2 = N3.frac (12274350046943197676218522321) (((1 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_ec85926f34719426
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12274350046943197676218522321 : Int) * (110789665794889 : Int) * (((1 * 2 ^ 162 : Nat) : Int) : Int) = (1359871139550316979041660012390277454217369 : Int) * ((1 * 2 ^ 108 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP2 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (1359871139550316979041660012390277454217369) (((1 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1359871139550316979041660012390277454217369 : Int) * ((1 * 2 ^ 162 : Nat) : Int) = (1359871139550316979041660012390277454217369 : Int) * ((1 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP2 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 2 q11EdgeS003G027082F02AtanP2 q11EdgeS003G027082F02AtanP3 q11EdgeS003G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71b119129aac208c : q11EdgeS003G027082F02AtanP4 = N3.frac (150659669074894478997849446970060773998690403996775227041) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanP4_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP4 = N3.frac (150659669074894478997849446970060773998690403996775227041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_71b119129aac208c
  have hBridge2 : q11EdgeS003G027082F02AtanP3 = N3.frac (1359871139550316979041660012390277454217369) (((1 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_a35f61c4380ee7d3
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1359871139550316979041660012390277454217369 : Int) * (110789665794889 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (150659669074894478997849446970060773998690403996775227041 : Int) * ((1 * 2 ^ 162 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP3 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (150659669074894478997849446970060773998690403996775227041) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150659669074894478997849446970060773998690403996775227041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (150659669074894478997849446970060773998690403996775227041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP3 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 3 q11EdgeS003G027082F02AtanP3 q11EdgeS003G027082F02AtanP4 q11EdgeS003G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58756c69517c569a : q11EdgeS003G027082F02AtanP5 = N3.frac (16691534385576132929795073466369847233540258880562405026763994712393449) (((1 * 2 ^ 270 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanP5_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP5 = N3.frac (16691534385576132929795073466369847233540258880562405026763994712393449) (((1 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_58756c69517c569a
  have hBridge2 : q11EdgeS003G027082F02AtanP4 = N3.frac (150659669074894478997849446970060773998690403996775227041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_71b119129aac208c
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150659669074894478997849446970060773998690403996775227041 : Int) * (110789665794889 : Int) * (((1 * 2 ^ 270 : Nat) : Int) : Int) = (16691534385576132929795073466369847233540258880562405026763994712393449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP4 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (16691534385576132929795073466369847233540258880562405026763994712393449) (((1 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16691534385576132929795073466369847233540258880562405026763994712393449 : Int) * ((1 * 2 ^ 270 : Nat) : Int) = (16691534385576132929795073466369847233540258880562405026763994712393449 : Int) * ((1 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP4 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 4 q11EdgeS003G027082F02AtanP4 q11EdgeS003G027082F02AtanP5 q11EdgeS003G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2776eeb63b5d66f : q11EdgeS003G027082F02AtanP6 = N3.frac (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161) (((1 * 2 ^ 324 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanP6_exact : (q11EdgeS003G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G027082F02AtanP6 = N3.frac (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161) (((1 * 2 ^ 324 : Nat) : Int)) := root158SharedFracBridge_b2776eeb63b5d66f
  have hBridge2 : q11EdgeS003G027082F02AtanP5 = N3.frac (16691534385576132929795073466369847233540258880562405026763994712393449) (((1 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_58756c69517c569a
  have hBridge3 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10525667 : Int) * (10525667 : Int) * (18014398509481984 : Int) = (110789665794889 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) = N3.frac (110789665794889) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082F02AtanDown ^ 2) = (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanDown) := pow_two q11EdgeS003G027082F02AtanDown
  have hBridge10 : (q11EdgeS003G027082F02AtanDown ^ 2) = N3.frac (110789665794889) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16691534385576132929795073466369847233540258880562405026763994712393449 : Int) * (110789665794889 : Int) * (((1 * 2 ^ 324 : Nat) : Int) : Int) = (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161 : Int) * ((1 * 2 ^ 270 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS003G027082F02AtanP5 * (q11EdgeS003G027082F02AtanDown ^ 2)) = N3.frac (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161) (((1 * 2 ^ 324 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161 : Int) * ((1 * 2 ^ 324 : Nat) : Int) = (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161 : Int) * ((1 * 2 ^ 324 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082F02AtanP5 * (q11EdgeS003G027082F02AtanDown ^ 2)) = q11EdgeS003G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082F02AtanDown ^ 2) 5 q11EdgeS003G027082F02AtanP5 q11EdgeS003G027082F02AtanP6 q11EdgeS003G027082F02AtanP5_exact hBridge19
def q11EdgeS003G027082F02AtanSeries : QI := ⟨((16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Rat) / (45045 * 2 ^ 351)), ((16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Rat) / (45045 * 2 ^ 351))⟩
def q11EdgeS003G027082F02AtanShifted : QI := ⟨((16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Rat) / (45045 * 2 ^ 351)), ((16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Rat) / (45045 * 2 ^ 351))⟩
def q11EdgeS003G027082F02AtanPositive : QI := ⟨((5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Rat) / (859165191650390625 * 2 ^ 351)), ((5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Rat) / (859165191650390625 * 2 ^ 351))⟩
def q11EdgeS003G027082F02AtanValue : QI := ⟨((820529339157 : Rat) / 549755813888), ((410264669579 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_32f2947b9cd2982c : q11EdgeS003G027082F02AtanSeries.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9b7581de869eafc : q11EdgeS003G027082F02AtanSeries.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanSeries_exact : atser q11EdgeS003G027082F02AtanRatio = q11EdgeS003G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082F02AtanRatio q11EdgeS003G027082F02AtanDown q11EdgeS003G027082F02AtanUp q11EdgeS003G027082F02AtanH0 q11EdgeS003G027082F02AtanP6 q11EdgeS003G027082F02AtanSeries
    q11EdgeS003G027082F02AtanDown_exact q11EdgeS003G027082F02AtanUp_exact q11EdgeS003G027082F02AtanH0_exact q11EdgeS003G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02AtanDown = N3.frac (10525667) (134217728) := rfl
  have hBridge5 : q11EdgeS003G027082F02AtanUp = N3.frac (86226264065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082F02AtanH0 = N3.frac (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877) (((3465 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_f66663b4fd267968
  have hBridge7 : q11EdgeS003G027082F02AtanP6 = N3.frac (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161) (((1 * 2 ^ 324 : Nat) : Int)) := root158SharedFracBridge_b2776eeb63b5d66f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (134217728 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134217727 rfl
  have hInt10 : (0 : Int) * 134217728 ≤ (10525667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10525667 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10525667 : Int) * (6560155280821138801206025775026069580930767709833151990225919633494136992573844012877 : Int) * (((3465 * 2 ^ 297 : Nat) : Int) : Int) = (69050009954214793582273825701341324727706810968056383409505284830921332436213754989487013959 : Int) * 134217728 * ((3465 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) = N3.frac (69050009954214793582273825701341324727706810968056383409505284830921332436213754989487013959) (((3465 * 2 ^ 297 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10525667 : Int) * (1849249516181877675503691436421380293714363543012366705820868577567246555844301282161 : Int) * (((1 * 2 ^ 351 : Nat) : Int) : Int) = (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387 : Int) * 134217728 * ((1 * 2 ^ 324 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) = N3.frac (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387) (((1 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387 : Int) * 1 * (((13 * 2 ^ 351 : Nat) : Int) : Int) = (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387 : Int) * ((1 * 2 ^ 351 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat)) = N3.frac (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387) (((13 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((69050009954214793582273825701341324727706810968056383409505284830921332436213754989487013959 : Int) * ((13 * 2 ^ 351 : Nat) : Int) - (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387 : Int) * ((3465 * 2 ^ 297 : Nat) : Int)) * (((45045 * 2 ^ 351 : Nat) : Int) : Int) = (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * ((3465 * 2 ^ 297 : Nat) : Int) * ((13 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) - ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat))) = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((69050009954214793582273825701341324727706810968056383409505284830921332436213754989487013959 : Int) * ((13 * 2 ^ 351 : Nat) : Int) + (19464584607241555847085913330523120651999583770688348827357424298236507353714019143699726387 : Int) * ((3465 * 2 ^ 297 : Nat) : Int)) * (((45045 * 2 ^ 351 : Nat) : Int) : Int) = (16170627153186068209822036380972070344752072408758623572028541791159902116884392898248929549571753968423121483 : Int) * ((3465 * 2 ^ 297 : Nat) : Int) * ((13 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) + ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat))) = N3.frac (16170627153186068209822036380972070344752072408758623572028541791159902116884392898248929549571753968423121483) (((45045 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86226264065 : Int) * 134217728 - (10525667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 134217728 := rfl
  have hBridge43 : (q11EdgeS003G027082F02AtanUp - q11EdgeS003G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16170627153186068209822036380972070344752072408758623572028541791159902116884392898248929549571753968423121483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 351 : Nat) : Int)) * (((45045 * 2 ^ 351 : Nat) : Int) : Int) = (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) + ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F02AtanUp - q11EdgeS003G027082F02AtanDown)) = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082F02AtanSeries.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_32f2947b9cd2982c
  have hBridge52 : q11EdgeS003G027082F02AtanSeries.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_d9b7581de869eafc
  have hInt53 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) = (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) - ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat))) = q11EdgeS003G027082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) = (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanH0) + ((q11EdgeS003G027082F02AtanDown * q11EdgeS003G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G027082F02AtanUp - q11EdgeS003G027082F02AtanDown)) = q11EdgeS003G027082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14f5f90c4ae1e16b : q11EdgeS003G027082F02AtanShifted.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a30a191cf14dd5ee : q11EdgeS003G027082F02AtanShifted.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanShifted_exact : atanS q11EdgeS003G027082F02AtanReduced = q11EdgeS003G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082F02AtanReduced q11EdgeS003G027082F02AtanRatio q11EdgeS003G027082F02AtanIndex q11EdgeS003G027082F02AtanSeries q11EdgeS003G027082F02AtanShifted
    q11EdgeS003G027082F02AtanIndex_exact q11EdgeS003G027082F02AtanRatio_exact q11EdgeS003G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02AtanSeries.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_32f2947b9cd2982c
  have hBridge5 : q11EdgeS003G027082F02AtanSeries.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_d9b7581de869eafc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) + (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * 1) * (((45045 * 2 ^ 351 : Nat) : Int) : Int) = (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * 1 * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G027082F02AtanSeries.lo) = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) + (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * 1) * (((45045 * 2 ^ 351 : Nat) : Int) : Int) = (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * 1 * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G027082F02AtanSeries.hi) = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G027082F02AtanShifted.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_14f5f90c4ae1e16b
  have hBridge17 : q11EdgeS003G027082F02AtanShifted.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_a30a191cf14dd5ee
  have hInt18 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) = (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G027082F02AtanSeries.lo) = q11EdgeS003G027082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) = (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G027082F02AtanSeries.hi) = q11EdgeS003G027082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G027082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fe2cc971114cdd8 : q11EdgeS003G027082F02AtanPositive.lo = N3.frac (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12a76b57241c5fb9 : q11EdgeS003G027082F02AtanPositive.hi = N3.frac (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS003G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082F02AtanPositive_exact : atanP q11EdgeS003G027082F02AtanMagnitude = q11EdgeS003G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082F02AtanMagnitude q11EdgeS003G027082F02AtanReduced q11EdgeS003G027082F02AtanShifted q11EdgeS003G027082F02AtanPositive
    q11EdgeS003G027082F02AtanReduced_exact q11EdgeS003G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02AtanMagnitude = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (1 : Int) * 48764920250000000 < (621824422336621229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573059502086621228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082F02AtanShifted.lo = N3.frac (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_14f5f90c4ae1e16b
  have hBridge24 : q11EdgeS003G027082F02AtanShifted.hi = N3.frac (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643) (((45045 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_a30a191cf14dd5ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) - (16170627153373989178636601604920280799350524508372449402515954728703387447400705178615704849524457732497453643 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) = (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Int) * 100000000000000000000 * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F02AtanShifted.hi) = N3.frac (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 351 : Nat) : Int) - (16170627153185933320250708196990050039372691883532505214913010920902528529934006119252968311419088129319259573 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) = (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Int) * 200000000000000000000 * ((45045 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F02AtanShifted.lo) = N3.frac (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082F02AtanPositive.lo = N3.frac (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_5fe2cc971114cdd8
  have hBridge46 : q11EdgeS003G027082F02AtanPositive.hi = N3.frac (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_12a76b57241c5fb9
  have hInt47 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) = (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082F02AtanShifted.hi) = q11EdgeS003G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) = (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082F02AtanShifted.lo) = q11EdgeS003G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082F02AtanValue_exact : atanI q11EdgeS003G027082F02AtanArgument = q11EdgeS003G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082F02AtanArgument q11EdgeS003G027082F02AtanMagnitude q11EdgeS003G027082F02AtanPositive q11EdgeS003G027082F02AtanValue
    q11EdgeS003G027082F02AtanMagnitude_exact q11EdgeS003G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02AtanArgument = N3.frac (621824422336621229) (48764920250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48764920250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48764920249999999 rfl
  have hInt7 : (0 : Int) * 48764920250000000 ≤ (621824422336621229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621824422336621229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082F02AtanPositive.lo = N3.frac (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_5fe2cc971114cdd8
  have hBridge10 : q11EdgeS003G027082F02AtanPositive.hi = N3.frac (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727) (((859165191650390625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_12a76b57241c5fb9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 351) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641058678314 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) ≤ (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 404345107506325193827039012797862420896684797217518903661293125389386062199787757506889046263325564946822877316918684942336 rfl
  have hInt13 : (5882059797484132737010904974481467377770322127249532237581509229855988990203282664576355619225199149026361282195167971510561 : Int) * 1099511627776 < ((1641058678314 : Int)+1) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3536643248407705691507335500022667755196655883365871264290660353240067251757647780957236996096812815136377122683081315057663 rfl
  have hBridge14 : (rdn q11EdgeS003G027082F02AtanPositive.lo) = N3.frac (1641058678314) 1099511627776 := root129_rdn_cert (1641058678314 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 351) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641058678316 : Int)-1) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) < (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 407173968515038242056148162725331326477271020171601520991023455957993392883647996481971390723159106833165272826373736497151 rfl
  have hInt17 : (5882059797487719617874457065307558352051307518811589146190608742092998251327975504238231838929625486935551153549241612629727 : Int) * 1099511627776 ≤ (1641058678316 : Int) * ((859165191650390625 * 2 ^ 351 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3533814387398992643278226350095198849616069660411788646960930022671459921073787541982154651636979273250034727173626263502848 rfl
  have hBridge18 : (rup q11EdgeS003G027082F02AtanPositive.hi) = N3.frac (1641058678316) 1099511627776 := root129_rup_cert (1641058678316 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082F02AtanValue.lo = N3.frac (820529339157) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G027082F02AtanValue.hi = N3.frac (410264669579) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641058678314 : Int) * 549755813888 = (820529339157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082F02AtanPositive.lo) = q11EdgeS003G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641058678316 : Int) * 274877906944 = (410264669579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082F02AtanPositive.hi) = q11EdgeS003G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082F02 : EV := ⟨⟨((1849345502109 : Rat) / 549755813888), ((231168187781 : Rat) / 68719476736)⟩, ⟨((3471820174827 : Rat) / 2199023255552), ((3471820174941 : Rat) / 2199023255552)⟩, ⟨((820529339157 : Rat) / 549755813888), ((410264669579 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G027082F02AtU_exact : edge q11EdgeS003G027082F02U q11EdgeS003G027082Y = q11EdgeS003G027082F02 := by
  refine q11Edge082_exact q11EdgeS003G027082F02U q11EdgeS003G027082Y q11EdgeS003G027082F02LogArgument q11EdgeS003G027082F02AtanArgument q11EdgeS003G027082F02LogValue q11EdgeS003G027082F02AtanValue q11EdgeS003G027082F02
    q11EdgeS003G027082F02LogArgument_exact q11EdgeS003G027082F02AtanArgument_exact q11EdgeS003G027082F02LogValue_exact q11EdgeS003G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082F02U = N3.frac (621824422336621229) (128627722502605000) := rfl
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
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (621824422336621229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621824422336621229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082F02LogValue.lo = N3.frac (3471820174827) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082F02LogValue.hi = N3.frac (3471820174941) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3471820174827 : Int) * (2199023255552 : Int) = (3471820174827 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) = N3.frac (3471820174827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3471820174941 : Int) * (2199023255552 : Int) = (3471820174941 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) = N3.frac (3471820174941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082F02AtanValue.lo = N3.frac (820529339157) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G027082F02AtanValue.hi = N3.frac (410264669579) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3471820174827 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1272796919275 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (1272796919275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11314214123676707836028518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (621824422336621229 : Int) * (1272796919275 : Int) * (11314214123676707836028518400 : Int) = (31658248363200319891350571559 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (31658248363200319891350571559) (11314214123676707836028518400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (820529339157 : Int) * (883922978412242799689728 : Int) = (500163097334703840365625 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.lo) = N3.frac (500163097334703840365625) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11314214123676707836028518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11314214123676707836028518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31658248363200319891350571559 : Int) * 883922978412242799689728 + (500163097334703840365625 : Int) * 11314214123676707836028518400) * (11314214123676707836028518400 : Int) = (38060336009084529048030571559 : Int) * 11314214123676707836028518400 * 883922978412242799689728 := rfl
  have hBridge57 : ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.lo)) = N3.frac (38060336009084529048030571559) (11314214123676707836028518400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3471820174941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1272796919389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (1272796919389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (621824422336621229 : Int) * (1272796919389 : Int) * (282855353091917695900712960000 : Int) = (791456209150895981430139109081 : Int) * 128627722502605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (791456209150895981430139109081) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (410264669579 : Int) * (441961489206121399844864 : Int) = (250081548667656700934375 : Int) * 25725544500521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.hi) = N3.frac (250081548667656700934375) (441961489206121399844864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (282855353091917695900712960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((791456209150895981430139109081 : Int) * 441961489206121399844864 + (250081548667656700934375 : Int) * 282855353091917695900712960000) * (282855353091917695900712960000 : Int) = (951508400298196270028139109081 : Int) * 282855353091917695900712960000 * 441961489206121399844864 := rfl
  have hBridge77 : ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.hi)) = N3.frac (951508400298196270028139109081) (282855353091917695900712960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11314214123676707836028518400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3698691004218 : Int) * 11314214123676707836028518400 ≤ (38060336009084529048030571559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10756700761939020065049411584 rfl
  have hInt80 : (38060336009084529048030571559 : Int) * 1099511627776 < ((3698691004218 : Int)+1) * 11314214123676707836028518400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557513361737687770979106815 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.lo))) = N3.frac (3698691004218) 1099511627776 := root129_rdn_cert (3698691004218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282855353091917695900712960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3698691004496 : Int)-1) * 282855353091917695900712960000 < (951508400298196270028139109081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74617938496911340751978233855 rfl
  have hInt84 : (951508400298196270028139109081 : Int) * 1099511627776 ≤ (3698691004496 : Int) * 282855353091917695900712960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208237414595006355148734726144 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.hi))) = N3.frac (3698691004496) 1099511627776 := root129_rup_cert (3698691004496 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082F02.g.lo = N3.frac (1849345502109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3698691004218 : Int) * 549755813888 = (1849345502109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.lo))) = q11EdgeS003G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082F02.g.hi = N3.frac (231168187781) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3698691004496 : Int) * 68719476736 = (231168187781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082F02AtanValue.hi))) = q11EdgeS003G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082F02.l.lo = N3.frac (3471820174827) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3471820174827 : Int) * 2199023255552 = (3471820174827 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.lo) = q11EdgeS003G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082F02.l.hi = N3.frac (3471820174941) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3471820174941 : Int) * 2199023255552 = (3471820174941 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082F02LogValue.hi) = q11EdgeS003G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082F02.a.lo = N3.frac (820529339157) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820529339157 : Int) * 549755813888 = (820529339157 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G027082F02AtanValue.lo = q11EdgeS003G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082F02.a.hi = N3.frac (410264669579) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410264669579 : Int) * 274877906944 = (410264669579 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G027082F02AtanValue.hi = q11EdgeS003G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082F02_exact : edge (q11EdgeS003G027082X + frequencyEdge 2) q11EdgeS003G027082Y = q11EdgeS003G027082F02 := by
  rw [q11EdgeS003G027082F02U_exact]
  exact q11EdgeS003G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
