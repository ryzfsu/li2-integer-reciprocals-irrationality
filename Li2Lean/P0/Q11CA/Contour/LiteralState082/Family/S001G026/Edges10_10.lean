/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082F01U : Rat := ((19549587991107613745981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082F01LogArgument : Rat := ((382528045623420105201027444946666063193652361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082F01AtanArgument : Rat := ((19549587991107613745981 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082F01U_exact : q11EdgeS001G026082X + frequencyEdge 1 = q11EdgeS001G026082F01U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 2 + (3 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (19549587991107613745981 : Int) * 5013030071942223845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G026082X + frequencyEdge 1) = N3.frac (19549587991107613745981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082F01U = N3.frac (19549587991107613745981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19549587991107613745981 : Int) * 5013030071942223845000 = (19549587991107613745981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X + frequencyEdge 1) = q11EdgeS001G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082F01LogArgument_exact : q11EdgeS001G026082F01U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082F01LogArgument := by
  have hBridge1 : q11EdgeS001G026082F01U = N3.frac (19549587991107613745981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19549587991107613745981 : Int) * (19549587991107613745981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (382186390622059024873204944946666063193652361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082F01U * q11EdgeS001G026082F01U) = N3.frac (382186390622059024873204944946666063193652361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01U ^ 2) = (q11EdgeS001G026082F01U * q11EdgeS001G026082F01U) := pow_two q11EdgeS001G026082F01U
  have hBridge8 : (q11EdgeS001G026082F01U ^ 2) = N3.frac (382186390622059024873204944946666063193652361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((382186390622059024873204944946666063193652361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082F01U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082F01LogArgument = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 = (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082F01U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082F01AtanArgument_exact : q11EdgeS001G026082F01U / q11EdgeS001G026082Y = q11EdgeS001G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G026082F01U = N3.frac (19549587991107613745981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19549587991107613745981 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (19549587991107613745981 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082F01U / q11EdgeS001G026082Y) = N3.frac (19549587991107613745981) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082F01AtanArgument = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19549587991107613745981 : Int) * 584512618650000000000 = (19549587991107613745981 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082F01U / q11EdgeS001G026082Y) = q11EdgeS001G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082F01LogK : Int := 4
def q11EdgeS001G026082F01LogDown : Rat := ((1046026063451 : Rat) / 1099511627776)
def q11EdgeS001G026082F01LogUp : Rat := ((261506515863 : Rat) / 274877906944)
def q11EdgeS001G026082F01LogY : Rat := ((-53485564325 : Rat) / 2145537691227)
theorem q11EdgeS001G026082F01LogK_exact : logRed q11EdgeS001G026082F01LogArgument = q11EdgeS001G026082F01LogK := by
  have hBridge1 : q11EdgeS001G026082F01LogArgument = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11513800848819197971331200081794254421778759 : Int) * 382528045623420105201027444946666063193652361 + (175259422063388275329813989419739065021368140 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082F01LogArgument.num = (382528045623420105201027444946666063193652361 : Int) ∧ q11EdgeS001G026082F01LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-11513800848819197971331200081794254421778759) (175259422063388275329813989419739065021368140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382528045623420105201027444946666063193652361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382528045623420105201027444946666063193652361 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382528045623420105201027444946666063193652361 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402087528035152927665348348225385344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382528045623420105201027444946666063193652361 : Int) * 1 * (402087528035152927665348348225385344400000000 : Int) = (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082F01LogArgument / pow2z (4 : Int)) = N3.frac (382528045623420105201027444946666063193652361) (402087528035152927665348348225385344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402087528035152927665348348225385344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402087528035152927665348348225385344399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382528045623420105201027444946666063193652361 : Int) * 3 ≤ (4 : Int) * 402087528035152927665348348225385344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460765975270351395058311058061543188019042917 rfl
  have hBridge42 : (q11EdgeS001G026082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402087528035152927665348348225385344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402087528035152927665348348225385344399999999 rfl
  have hInt45 : (2 : Int) * 402087528035152927665348348225385344400000000 ≤ (382528045623420105201027444946666063193652361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343409080799954460272385638389227500780957083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382528045623420105201027444946666063193652361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G026082F01LogDown_exact : rdn (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK) = q11EdgeS001G026082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogArgument = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402087528035152927665348348225385344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382528045623420105201027444946666063193652361 : Int) * 1 * (402087528035152927665348348225385344400000000 : Int) = (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK) = N3.frac (382528045623420105201027444946666063193652361) (402087528035152927665348348225385344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402087528035152927665348348225385344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046026063451 : Int) * 402087528035152927665348348225385344400000000 ≤ (382528045623420105201027444946666063193652361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24014905304765106134055136070501029375579136 rfl
  have hInt18 : (382528045623420105201027444946666063193652361 : Int) * 1099511627776 < ((1046026063451 : Int)+1) * 402087528035152927665348348225385344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378072622730387821531293212154884315024420863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK)) = N3.frac (1046026063451) 1099511627776 := root129_rdn_cert (1046026063451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F01LogDown = N3.frac (1046026063451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046026063451 : Int) * 1099511627776 = (1046026063451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK)) = q11EdgeS001G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F01LogUp_exact : rup (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK) = q11EdgeS001G026082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogArgument = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402087528035152927665348348225385344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382528045623420105201027444946666063193652361 : Int) * 1 * (402087528035152927665348348225385344400000000 : Int) = (382528045623420105201027444946666063193652361 : Int) * 25130470502197057979084271764086584025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK) = N3.frac (382528045623420105201027444946666063193652361) (402087528035152927665348348225385344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402087528035152927665348348225385344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046026063452 : Int)-1) * 402087528035152927665348348225385344400000000 < (382528045623420105201027444946666063193652361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24014905304765106134055136070501029375579135 rfl
  have hInt18 : (382528045623420105201027444946666063193652361 : Int) * 1099511627776 ≤ (1046026063452 : Int) * 402087528035152927665348348225385344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378072622730387821531293212154884315024420864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK)) = N3.frac (1046026063452) 1099511627776 := root129_rup_cert (1046026063452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F01LogUp = N3.frac (261506515863) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046026063452 : Int) * 274877906944 = (261506515863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082F01LogArgument / pow2z q11EdgeS001G026082F01LogK)) = q11EdgeS001G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F01LogY_exact : logCoordinate q11EdgeS001G026082F01LogDown = q11EdgeS001G026082F01LogY := by
  have hBridge1 : q11EdgeS001G026082F01LogDown = N3.frac (1046026063451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046026063451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53485564325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082F01LogDown - (1 : Rat)) = N3.frac (-53485564325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046026063451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145537691227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082F01LogDown + (1 : Rat)) = N3.frac (2145537691227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53485564325 : Int) * 1099511627776 * (2145537691227 : Int) = (-53485564325 : Int) * 1099511627776 * (2145537691227 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082F01LogDown - (1 : Rat)) / (q11EdgeS001G026082F01LogDown + (1 : Rat))) = N3.frac (-53485564325) (2145537691227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082F01LogDown = ((q11EdgeS001G026082F01LogDown - (1 : Rat)) / (q11EdgeS001G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082F01LogDown = N3.frac (-53485564325) (2145537691227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt23 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53485564325 : Int) * 2145537691227 = (-53485564325 : Int) * 2145537691227 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082F01LogDown = q11EdgeS001G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082F01LogH0 : Rat := ((22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764 : Rat) / 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139)
def q11EdgeS001G026082F01LogH1 : Rat := ((1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697 : Rat) / 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091)
def q11EdgeS001G026082F01LogH2 : Rat := ((1073500876165879173109459115710593589406348487110462630246212515342066367904 : Rat) / 5365121719142468383709474065494996213728741381400519883415935949064077198895)
def q11EdgeS001G026082F01LogH3 : Rat := ((33315720349373437776672883269427856999435750659393 : Rat) / 233097318952265390295611335099161411652726077148251)
def q11EdgeS001G026082F01LogH4 : Rat := ((5629155353283668326085716 : Rat) / 50636651829232541520420819)
def q11EdgeS001G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F01LogP1 : Rat := ((2860705591163712705625 : Rat) / 4603331984475685592765529)
def q11EdgeS001G026082F01LogP2 : Rat := ((8183636479315326985625151148733057906640625 : Rat) / 21190665359296853663237394099923764695702370649841)
def q11EdgeS001G026082F01LogP3 : Rat := ((23410974632428677029651208049749000296662257666010310373291015625 : Rat) / 97547667620772152431081346645363567522340752389100361516653380892074130889)
def q11EdgeS001G026082F01LogP4 : Rat := ((66971906025580560285849622229184658915196567584543811407842350978863335278472900390625 : Rat) / 449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281)
def q11EdgeS001G026082F01LogP5 : Rat := ((191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625 : Rat) / 2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649)
def q11EdgeS001G026082F01LogP6 : Rat := ((548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625 : Rat) / 9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321)
theorem q11EdgeS001G026082F01LogH6_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 6 0 = q11EdgeS001G026082F01LogH6 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082F01LogH5_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 5 1 = q11EdgeS001G026082F01LogH5 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4603331984475685592765529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH6)) = q11EdgeS001G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 5 0 q11EdgeS001G026082F01LogH6 q11EdgeS001G026082F01LogH5 q11EdgeS001G026082F01LogH6_exact hBridge32
theorem q11EdgeS001G026082F01LogH4_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 4 2 = q11EdgeS001G026082F01LogH4 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH4 = N3.frac (5629155353283668326085716) (50636651829232541520420819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (1 : Int) * (50636651829232541520420819 : Int) = (2860705591163712705625 : Int) * 4603331984475685592765529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH5) = N3.frac (2860705591163712705625) (50636651829232541520420819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50636651829232541520420819 + (2860705591163712705625 : Int) * 9) * (50636651829232541520420819 : Int) = (5629155353283668326085716 : Int) * 9 * 50636651829232541520420819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH5)) = N3.frac (5629155353283668326085716) (50636651829232541520420819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5629155353283668326085716 : Int) * 50636651829232541520420819 = (5629155353283668326085716 : Int) * 50636651829232541520420819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH5)) = q11EdgeS001G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 4 1 q11EdgeS001G026082F01LogH5 q11EdgeS001G026082F01LogH4 q11EdgeS001G026082F01LogH5_exact hBridge32
theorem q11EdgeS001G026082F01LogH3_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 3 3 = q11EdgeS001G026082F01LogH3 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH3 = N3.frac (33315720349373437776672883269427856999435750659393) (233097318952265390295611335099161411652726077148251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH4 = N3.frac (5629155353283668326085716) (50636651829232541520420819) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50636651829232541520420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (5629155353283668326085716 : Int) * (233097318952265390295611335099161411652726077148251 : Int) = (16103356192667734442692540976226763332025352500 : Int) * 4603331984475685592765529 * 50636651829232541520420819 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH4) = N3.frac (16103356192667734442692540976226763332025352500) (233097318952265390295611335099161411652726077148251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233097318952265390295611335099161411652726077148251 + (16103356192667734442692540976226763332025352500 : Int) * 7) * (233097318952265390295611335099161411652726077148251 : Int) = (33315720349373437776672883269427856999435750659393 : Int) * 7 * 233097318952265390295611335099161411652726077148251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH4)) = N3.frac (33315720349373437776672883269427856999435750659393) (233097318952265390295611335099161411652726077148251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33315720349373437776672883269427856999435750659393 : Int) * 233097318952265390295611335099161411652726077148251 = (33315720349373437776672883269427856999435750659393 : Int) * 233097318952265390295611335099161411652726077148251 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH4)) = q11EdgeS001G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 3 2 q11EdgeS001G026082F01LogH4 q11EdgeS001G026082F01LogH3 q11EdgeS001G026082F01LogH4_exact hBridge32
theorem q11EdgeS001G026082F01LogH2_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 2 4 = q11EdgeS001G026082F01LogH2 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH2 = N3.frac (1073500876165879173109459115710593589406348487110462630246212515342066367904) (5365121719142468383709474065494996213728741381400519883415935949064077198895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH3 = N3.frac (33315720349373437776672883269427856999435750659393) (233097318952265390295611335099161411652726077148251) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (233097318952265390295611335099161411652726077148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1073024343828493676741894813098999242745748276280103976683187189812815439779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (33315720349373437776672883269427856999435750659393 : Int) * (1073024343828493676741894813098999242745748276280103976683187189812815439779 : Int) = (95306467477099273512860522318869332120042166071730712605065105850185625 : Int) * 4603331984475685592765529 * 233097318952265390295611335099161411652726077148251 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH3) = N3.frac (95306467477099273512860522318869332120042166071730712605065105850185625) (1073024343828493676741894813098999242745748276280103976683187189812815439779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1073024343828493676741894813098999242745748276280103976683187189812815439779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5365121719142468383709474065494996213728741381400519883415935949064077198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1073024343828493676741894813098999242745748276280103976683187189812815439779 + (95306467477099273512860522318869332120042166071730712605065105850185625 : Int) * 5) * (5365121719142468383709474065494996213728741381400519883415935949064077198895 : Int) = (1073500876165879173109459115710593589406348487110462630246212515342066367904 : Int) * 5 * 1073024343828493676741894813098999242745748276280103976683187189812815439779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH3)) = N3.frac (1073500876165879173109459115710593589406348487110462630246212515342066367904) (5365121719142468383709474065494996213728741381400519883415935949064077198895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5365121719142468383709474065494996213728741381400519883415935949064077198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5365121719142468383709474065494996213728741381400519883415935949064077198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1073500876165879173109459115710593589406348487110462630246212515342066367904 : Int) * 5365121719142468383709474065494996213728741381400519883415935949064077198895 = (1073500876165879173109459115710593589406348487110462630246212515342066367904 : Int) * 5365121719142468383709474065494996213728741381400519883415935949064077198895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH3)) = q11EdgeS001G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 2 3 q11EdgeS001G026082F01LogH3 q11EdgeS001G026082F01LogH2 q11EdgeS001G026082F01LogH3_exact hBridge32
theorem q11EdgeS001G026082F01LogH1_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 1 5 = q11EdgeS001G026082F01LogH1 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH1 = N3.frac (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697) (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH2 = N3.frac (1073500876165879173109459115710593589406348487110462630246212515342066367904) (5365121719142468383709474065494996213728741381400519883415935949064077198895) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5365121719142468383709474065494996213728741381400519883415935949064077198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (1073500876165879173109459115710593589406348487110462630246212515342066367904 : Int) * (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) = (614193991713374985374522140607159663051360141793557105863677024931256789390284451746376100052000 : Int) * 4603331984475685592765529 * 5365121719142468383709474065494996213728741381400519883415935949064077198895 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH2) = N3.frac (614193991713374985374522140607159663051360141793557105863677024931256789390284451746376100052000) (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 + (614193991713374985374522140607159663051360141793557105863677024931256789390284451746376100052000 : Int) * 3) * (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) = (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697 : Int) * 3 * 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH2)) = N3.frac (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697) (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697 : Int) * 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 = (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697 : Int) * 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH2)) = q11EdgeS001G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 1 4 q11EdgeS001G026082F01LogH2 q11EdgeS001G026082F01LogH1 q11EdgeS001G026082F01LogH2_exact hBridge32
theorem q11EdgeS001G026082F01LogH0_exact : hsum (q11EdgeS001G026082F01LogY ^ 2) 0 6 = q11EdgeS001G026082F01LogH0 := by
  have hBridge1 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt2 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge6 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge8 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F01LogH0 = N3.frac (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764) (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F01LogH1 = N3.frac (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697) (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091) := rfl
  have hInt19 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2860705591163712705625 : Int) * (1647109954680626766229914895440018217581903301469459538538029202387244623130365510926489294422244697 : Int) * (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) = (4711896656616278436680804073509734268524379632234664752164705364750985958151801065222385109444321582350463827531678320625 : Int) * 4603331984475685592765529 * 4939487282066740173733621119898233173756555823982997944296496576086940099022925679424228754966578091 := rfl
  have hBridge23 : ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH1) = N3.frac (4711896656616278436680804073509734268524379632234664752164705364750985958151801065222385109444321582350463827531678320625) (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 + (4711896656616278436680804073509734268524379632234664752164705364750985958151801065222385109444321582350463827531678320625 : Int) * 1) * (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) = (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764 : Int) * 1 * 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH1)) = N3.frac (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764) (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764 : Int) * 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 = (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764 : Int) * 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F01LogY ^ 2) * q11EdgeS001G026082F01LogH1)) = q11EdgeS001G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 0 5 q11EdgeS001G026082F01LogH1 q11EdgeS001G026082F01LogH0 q11EdgeS001G026082F01LogH1_exact hBridge32
theorem q11EdgeS001G026082F01LogP0_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F01LogP0 := by
  have hBridge1 : q11EdgeS001G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082F01LogP1_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F01LogP1 := by
  have hBridge1 : q11EdgeS001G026082F01LogP1 = N3.frac (2860705591163712705625) (4603331984475685592765529) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2860705591163712705625 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 1 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP0 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2860705591163712705625 : Int) * 4603331984475685592765529 = (2860705591163712705625 : Int) * 4603331984475685592765529 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP0 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 0 q11EdgeS001G026082F01LogP0 q11EdgeS001G026082F01LogP1 q11EdgeS001G026082F01LogP0_exact hBridge19
theorem q11EdgeS001G026082F01LogP2_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F01LogP2 := by
  have hBridge1 : q11EdgeS001G026082F01LogP2 = N3.frac (8183636479315326985625151148733057906640625) (21190665359296853663237394099923764695702370649841) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP1 = N3.frac (2860705591163712705625) (4603331984475685592765529) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21190665359296853663237394099923764695702370649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2860705591163712705625 : Int) * (2860705591163712705625 : Int) * (21190665359296853663237394099923764695702370649841 : Int) = (8183636479315326985625151148733057906640625 : Int) * 4603331984475685592765529 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP1 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (8183636479315326985625151148733057906640625) (21190665359296853663237394099923764695702370649841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21190665359296853663237394099923764695702370649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21190665359296853663237394099923764695702370649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8183636479315326985625151148733057906640625 : Int) * 21190665359296853663237394099923764695702370649841 = (8183636479315326985625151148733057906640625 : Int) * 21190665359296853663237394099923764695702370649841 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP1 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 1 q11EdgeS001G026082F01LogP1 q11EdgeS001G026082F01LogP2 q11EdgeS001G026082F01LogP1_exact hBridge19
theorem q11EdgeS001G026082F01LogP3_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F01LogP3 := by
  have hBridge1 : q11EdgeS001G026082F01LogP3 = N3.frac (23410974632428677029651208049749000296662257666010310373291015625) (97547667620772152431081346645363567522340752389100361516653380892074130889) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP2 = N3.frac (8183636479315326985625151148733057906640625) (21190665359296853663237394099923764695702370649841) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (21190665359296853663237394099923764695702370649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97547667620772152431081346645363567522340752389100361516653380892074130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8183636479315326985625151148733057906640625 : Int) * (2860705591163712705625 : Int) * (97547667620772152431081346645363567522340752389100361516653380892074130889 : Int) = (23410974632428677029651208049749000296662257666010310373291015625 : Int) * 21190665359296853663237394099923764695702370649841 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP2 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (23410974632428677029651208049749000296662257666010310373291015625) (97547667620772152431081346645363567522340752389100361516653380892074130889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97547667620772152431081346645363567522340752389100361516653380892074130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97547667620772152431081346645363567522340752389100361516653380892074130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23410974632428677029651208049749000296662257666010310373291015625 : Int) * 97547667620772152431081346645363567522340752389100361516653380892074130889 = (23410974632428677029651208049749000296662257666010310373291015625 : Int) * 97547667620772152431081346645363567522340752389100361516653380892074130889 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP2 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 2 q11EdgeS001G026082F01LogP2 q11EdgeS001G026082F01LogP3 q11EdgeS001G026082F01LogP2_exact hBridge19
theorem q11EdgeS001G026082F01LogP4_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F01LogP4 := by
  have hBridge1 : q11EdgeS001G026082F01LogP4 = N3.frac (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625) (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP3 = N3.frac (23410974632428677029651208049749000296662257666010310373291015625) (97547667620772152431081346645363567522340752389100361516653380892074130889) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (97547667620772152431081346645363567522340752389100361516653380892074130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23410974632428677029651208049749000296662257666010310373291015625 : Int) * (2860705591163712705625 : Int) * (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 : Int) = (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625 : Int) * 97547667620772152431081346645363567522340752389100361516653380892074130889 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP3 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625) (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625 : Int) * 449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 = (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625 : Int) * 449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP3 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 3 q11EdgeS001G026082F01LogP3 q11EdgeS001G026082F01LogP4 q11EdgeS001G026082F01LogP3_exact hBridge19
theorem q11EdgeS001G026082F01LogP5_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F01LogP5 := by
  have hBridge1 : q11EdgeS001G026082F01LogP5 = N3.frac (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625) (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP4 = N3.frac (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625) (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66971906025580560285849622229184658915196567584543811407842350978863335278472900390625 : Int) * (2860705591163712705625 : Int) * (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 : Int) = (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625 : Int) * 449044298369703652157601919990748470341505074907545267663317870553358190820265970856748068633325281 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP4 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625) (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625 : Int) * 2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 = (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625 : Int) * 2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP4 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 4 q11EdgeS001G026082F01LogP4 q11EdgeS001G026082F01LogP5 q11EdgeS001G026082F01LogP4_exact hBridge19
theorem q11EdgeS001G026082F01LogP6_exact : (q11EdgeS001G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F01LogP6 := by
  have hBridge1 : q11EdgeS001G026082F01LogP6 = N3.frac (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625) (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321) := rfl
  have hBridge2 : q11EdgeS001G026082F01LogP5 = N3.frac (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625) (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649) := rfl
  have hBridge3 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hInt4 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge8 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge10 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge9.trans hBridge8
  have hInt11 : (2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191586906018269049766953606482066302187154780101863453986843032988746277678245551894997332825565338134765625 : Int) * (2860705591163712705625 : Int) * (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 : Int) = (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625 : Int) * 2067099981131699781826673076361033231365818374866309943042854151481167577558691163746909192974907774929782963453852221038649 * 4603331984475685592765529 := rfl
  have hBridge15 : (q11EdgeS001G026082F01LogP5 * (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625) (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625 : Int) * 9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 = (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625 : Int) * 9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 := rfl
  have hBridge19 : (q11EdgeS001G026082F01LogP5 * (q11EdgeS001G026082F01LogY ^ 2)) = q11EdgeS001G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01LogY ^ 2) 5 q11EdgeS001G026082F01LogP5 q11EdgeS001G026082F01LogP6 q11EdgeS001G026082F01LogP5_exact hBridge19
def q11EdgeS001G026082F01LogPositive : QI := ⟨((2993663286935 : Rat) / 1099511627776), ((2993663286937 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F01LogPositive_exact : logPos q11EdgeS001G026082F01LogArgument q11EdgeS001G026082F01LogK = q11EdgeS001G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082F01LogArgument q11EdgeS001G026082F01LogK q11EdgeS001G026082F01LogDown q11EdgeS001G026082F01LogUp q11EdgeS001G026082F01LogY q11EdgeS001G026082F01LogH0 q11EdgeS001G026082F01LogP6 q11EdgeS001G026082F01LogPositive
    q11EdgeS001G026082F01LogDown_exact q11EdgeS001G026082F01LogUp_exact q11EdgeS001G026082F01LogY_exact q11EdgeS001G026082F01LogH0_exact q11EdgeS001G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01LogDown = N3.frac (1046026063451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082F01LogUp = N3.frac (261506515863) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G026082F01LogY = N3.frac (-53485564325) (2145537691227) := rfl
  have hBridge7 : q11EdgeS001G026082F01LogH0 = N3.frac (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764) (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139) := rfl
  have hBridge8 : q11EdgeS001G026082F01LogP6 = N3.frac (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625) (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046026063451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046026063450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145537691227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145537691226 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53485564325 : Int) * 1 < (0 : Int) * 2145537691227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53485564324 rfl
  have hBridge16 : q11EdgeS001G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082F01LogY) = N3.frac (53485564325) (2145537691227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53485564325) (2145537691227))
  have hInt18 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53485564325 : Int) * (22742811689105313878530084644044875279292526503161644038223560371657594339103754602281223507833429845809963061819906109745764 : Int) * (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) = (-1216412117529004167149436078676756904937202766776619428079158996988813168898889729629327171667927053403443611068842539798267569818269300 : Int) * 2145537691227 * 22738099792448697600093403839971365545024002123529409373471395666292843353145602801216001122723985524227612597992374431425139 := rfl
  have hBridge22 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0) = N3.frac (-1216412117529004167149436078676756904937202766776619428079158996988813168898889729629327171667927053403443611068842539798267569818269300) (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1216412117529004167149436078676756904937202766776619428079158996988813168898889729629327171667927053403443611068842539798267569818269300 : Int) * (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) = (-2432824235058008334298872157353513809874405533553238856158317993977626337797779459258654343335854106806887222137685079596535139636538600 : Int) * 1 * 48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) = N3.frac (-2432824235058008334298872157353513809874405533553238856158317993977626337797779459258654343335854106806887222137685079596535139636538600) (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20415965724340316968029428225432077974668117730990705309924746743981245912177675832673678450996214157937493725797919571428357337388104701565191533149331020993867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53485564325 : Int) * (548073733240219029557154850917406662530519820191474296509861084066797682717364332672252637448033949796961462588369846343994140625 : Int) * (20415965724340316968029428225432077974668117730990705309924746743981245912177675832673678450996214157937493725797919571428357337388104701565191533149331020993867 : Int) = (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 2145537691227 * 9515547458252639801798792538864679431234394241224493975653390938965297426244353642965767024618065795307062163497185778552932522524764641364703930321 := rfl
  have hBridge32 : ((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) = N3.frac (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125) (20415965724340316968029428225432077974668117730990705309924746743981245912177675832673678450996214157937493725797919571428357337388104701565191533149331020993867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145537691227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53485564325 : Int) * (-53485564325 : Int) * (4603331984475685592765529 : Int) = (2860705591163712705625 : Int) * 2145537691227 * 2145537691227 := rfl
  have hBridge37 : (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) = N3.frac (2860705591163712705625) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082F01LogY ^ 2) = (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogY) := pow_two q11EdgeS001G026082F01LogY
  have hBridge39 : (q11EdgeS001G026082F01LogY ^ 2) = N3.frac (2860705591163712705625) (4603331984475685592765529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4603331984475685592765529 - (2860705591163712705625 : Int) * 1) * (4603331984475685592765529 : Int) = (4600471278884521880059904 : Int) * 1 * 4603331984475685592765529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2)) = N3.frac (4600471278884521880059904) (4603331984475685592765529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20415965724340316968029428225432077974668117730990705309924746743981245912177675832673678450996214157937493725797919571428357337388104701565191533149331020993867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4603331984475685592765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20403278377980421697297634615280293804587418121102339116700678545452861721445639986381908709973302500676426547636544315214647657471789307884676549591507237076992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4600471278884521880059904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 4603331984475685592765529 * (20403278377980421697297634615280293804587418121102339116700678545452861721445639986381908709973302500676426547636544315214647657471789307884676549591507237076992 : Int) = (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 20415965724340316968029428225432077974668117730990705309924746743981245912177675832673678450996214157937493725797919571428357337388104701565191533149331020993867 * (4600471278884521880059904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))) = N3.frac (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125) (20403278377980421697297634615280293804587418121102339116700678545452861721445639986381908709973302500676426547636544315214647657471789307884676549591507237076992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20403278377980421697297634615280293804587418121102339116700678545452861721445639986381908709973302500676426547636544315214647657471789307884676549591507237076992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * (10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 : Int) = (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 1 * 20403278377980421697297634615280293804587418121102339116700678545452861721445639986381908709973302500676426547636544315214647657471789307884676549591507237076992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2)))) = N3.frac (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125) (10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G026082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261506515863 : Int) * 1099511627776 - (1046026063451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046026063451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046026063451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046026063451 : Int) = (1 : Int) * 1099511627776 * (1046026063451 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) / q11EdgeS001G026082F01LogDown) = N3.frac (1) (1046026063451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2432824235058008334298872157353513809874405533553238856158317993977626337797779459258654343335854106806887222137685079596535139636538600 : Int) * 10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 - (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553) * (112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456 : Int) = (-5596069009979287136360149847847368175638841573403074772079329363456336441210803669023084917970562865269854410297337788923324400876593689970670351628714469381575 : Int) * 48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 * 10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) = N3.frac (-5596069009979287136360149847847368175638841573403074772079329363456336441210803669023084917970562865269854410297337788923324400876593689970670351628714469381575) (112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5596069009979287136360149847847368175638841573403074772079329363456336441210803669023084917970562865269854410297337788923324400876593689970670351628714469381575 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456) * (53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000 : Int) = (145692052074103750269616173599551725078547373833815923383575998808735062674929156826911769708277451549159572121232431123820724454658630011695539046130421126735296762021390591629 : Int) * 112218031078892319335136990384041615925230799666062865141853731999990739467951019925100497904853163753720346012000993733680562116094841193365721022753289803923456 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogK : Rat) * L2.lo)) = N3.frac (145692052074103750269616173599551725078547373833815923383575998808735062674929156826911769708277451549159572121232431123820724454658630011695539046130421126735296762021390591629) (53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2432824235058008334298872157353513809874405533553238856158317993977626337797779459258654343335854106806887222137685079596535139636538600 : Int) * 10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 + (29314032914062625582468282042728739310959685118538532302562298008668940055740530809602467582877723666649202996816336413522064685821533203125 : Int) * 48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553) * (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) = (-1865356336659762378571747041245996804274846456154347502412738763616162910184811037610789412248090395819533374491342622752347311648878096291061642846880246304275 : Int) * 48785450131579506537747497414363899809261254034416834239792750840183360473981189662088162876978659786827081205938738332951599565347555553 * 10201639188990210848648817307640146902293709060551169558350339272726430860722819993190954354986651250338213273818272157607323828735894653942338274795753618538496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) = N3.frac (-1865356336659762378571747041245996804274846456154347502412738763616162910184811037610789412248090395819533374491342622752347311648878096291061642846880246304275) (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046026063451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1865356336659762378571747041245996804274846456154347502412738763616162910184811037610789412248090395819533374491342622752347311648878096291061642846880246304275 : Int) * 1046026063451 + (1 : Int) * 37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152) * (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) = (-1865356336624002265447775136835809081027821387725752690850452963254902044192027838740751521087712036246141226851989851273026885473811868359916159587372501077523 : Int) * 37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 * 1046026063451 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) / q11EdgeS001G026082F01LogDown)) = N3.frac (-1865356336624002265447775136835809081027821387725752690850452963254902044192027838740751521087712036246141226851989851273026885473811868359916159587372501077523) (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1865356336624002265447775136835809081027821387725752690850452963254902044192027838740751521087712036246141226851989851273026885473811868359916159587372501077523 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152) * (17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000 : Int) = (48564017358051635174098300021219668318720135291750703576237689133658764509845601110247368014626932924183992976275700932550748993561969964681143319289125006627662970091135737297 : Int) * 37406010359630773111712330128013871975076933222020955047284577333330246489317006641700165968284387917906782004000331244560187372031613731121907007584429934641152 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) / q11EdgeS001G026082F01LogDown)) + ((q11EdgeS001G026082F01LogK : Rat) * L2.hi)) = N3.frac (48564017358051635174098300021219668318720135291750703576237689133658764509845601110247368014626932924183992976275700932550748993561969964681143319289125006627662970091135737297) (17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993663286935 : Int) * 53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000 ≤ (145692052074103750269616173599551725078547373833815923383575998808735062674929156826911769708277451549159572121232431123820724454658630011695539046130421126735296762021390591629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28051320471520323466560633330075485068328966981115247531304824238128712182233818040983209488516358438071803519593510971102757013670011319896001266618767804561265533093469487104 rfl
  have hInt115 : (145692052074103750269616173599551725078547373833815923383575998808735062674929156826911769708277451549159572121232431123820724454658630011695539046130421126735296762021390591629 : Int) * 1099511627776 < ((2993663286935 : Int)+1) * 53509727038808974902695174400349433863273048241645271845747819900508279546714315378713845207621175648555920606613633028831749971434994312937603484512944128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25458406567288651436134541070273948794944081260530024314442995662379567364480497337730635719104817210484117087020122057728992957764982993041602217894176323438734466906530512895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogK : Rat) * L2.lo))) = N3.frac (2993663286935) 1099511627776 := root129_rdn_cert (2993663286935 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993663286937 : Int)-1) * 17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000 < (48564017358051635174098300021219668318720135291750703576237689133658764509845601110247368014626932924183992976275700932550748993561969964681143319289125006627662970091135737297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10262462858263489160369865285213657505134182474140060459225848449689809959468608975936380315736765535438991410585251104978945688034107363777772122928396659623457583990384361471 rfl
  have hInt119 : (48564017358051635174098300021219668318720135291750703576237689133658764509845601110247368014626932924183992976275700932550748993561969964681143319289125006627662970091135737297 : Int) * 1099511627776 ≤ (2993663286937 : Int) * 17836575679602991634231724800116477954424349413881757281915939966836093182238105126237948402540391882851973535537877676277249990478331437645867828170981376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7574112821339502473861859514902820449290166939741696822690091517146283222769496150301568086803626347412982124952626571298304302444224073868095705242584716376542416009615638528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) / q11EdgeS001G026082F01LogDown)) + ((q11EdgeS001G026082F01LogK : Rat) * L2.hi))) = N3.frac (2993663286937) 1099511627776 := root129_rup_cert (2993663286937 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082F01LogPositive.lo = N3.frac (2993663286935) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082F01LogPositive.hi = N3.frac (2993663286937) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993663286935 : Int) * 1099511627776 = (2993663286935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogK : Rat) * L2.lo))) = q11EdgeS001G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993663286937 : Int) * 1099511627776 = (2993663286937 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082F01LogY * q11EdgeS001G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F01LogY) * q11EdgeS001G026082F01LogP6) / ((1 : Rat) - (q11EdgeS001G026082F01LogY ^ 2))))) + ((q11EdgeS001G026082F01LogUp - q11EdgeS001G026082F01LogDown) / q11EdgeS001G026082F01LogDown)) + ((q11EdgeS001G026082F01LogK : Rat) * L2.hi))) = q11EdgeS001G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082F01LogValue : QI := ⟨((2993663286935 : Rat) / 1099511627776), ((2993663286937 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F01LogValue_exact : logI q11EdgeS001G026082F01LogArgument = q11EdgeS001G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082F01LogArgument q11EdgeS001G026082F01LogK q11EdgeS001G026082F01LogPositive q11EdgeS001G026082F01LogValue q11EdgeS001G026082F01LogK_exact q11EdgeS001G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01LogArgument = N3.frac (382528045623420105201027444946666063193652361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (382528045623420105201027444946666063193652361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382528045623420105201027444946666063193652360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F01LogPositive.lo = N3.frac (2993663286935) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082F01LogPositive.hi = N3.frac (2993663286937) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082F01LogValue.lo = N3.frac (2993663286935) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082F01LogValue.hi = N3.frac (2993663286937) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993663286935 : Int) * 1099511627776 = (2993663286935 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082F01LogPositive.lo = q11EdgeS001G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993663286937 : Int) * 1099511627776 = (2993663286937 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082F01LogPositive.hi = q11EdgeS001G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082F01AtanMagnitude : Rat := ((19549587991107613745981 : Rat) / 584512618650000000000)
def q11EdgeS001G026082F01AtanReduced : Rat := ((584512618650000000000 : Rat) / 19549587991107613745981)
def q11EdgeS001G026082F01AtanRatio : Rat := ((584512618650000000000 : Rat) / 19549587991107613745981)
def q11EdgeS001G026082F01AtanDown : Rat := ((32874269323 : Rat) / 1099511627776)
def q11EdgeS001G026082F01AtanUp : Rat := ((8218567331 : Rat) / 274877906944)
def q11EdgeS001G026082F01AtanIndex : Nat := 0
theorem q11EdgeS001G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082F01AtanArgument = q11EdgeS001G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082F01AtanArgument = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (19549587991107613745981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19549587991107613745981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082F01AtanMagnitude = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19549587991107613745981 : Int) * 584512618650000000000 = (19549587991107613745981 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082F01AtanArgument = q11EdgeS001G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082F01AtanMagnitude = q11EdgeS001G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G026082F01AtanMagnitude = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (19549587991107613745981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18965075372457613745980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (19549587991107613745981 : Int) = (584512618650000000000 : Int) * 1 * (19549587991107613745981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082F01AtanMagnitude) = N3.frac (584512618650000000000) (19549587991107613745981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082F01AtanReduced = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hInt14 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 19549587991107613745981 = (584512618650000000000 : Int) * 19549587991107613745981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082F01AtanMagnitude) = q11EdgeS001G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082F01AtanIndex_exact : atIdx q11EdgeS001G026082F01AtanReduced = q11EdgeS001G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G026082F01AtanReduced = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19549587991107613745981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19549587991107613745980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 19549587991107613745981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14873487041907613745980 rfl
  have hBridge13 : q11EdgeS001G026082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082F01AtanIndex]
theorem q11EdgeS001G026082F01AtanRatio_exact : (q11EdgeS001G026082F01AtanReduced - (q11EdgeS001G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082F01AtanReduced * ((q11EdgeS001G026082F01AtanIndex : Rat) / 4)) = q11EdgeS001G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G026082F01AtanReduced = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 19549587991107613745981) * (19549587991107613745981 : Int) = (584512618650000000000 : Int) * 19549587991107613745981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082F01AtanReduced - ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (19549587991107613745981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19549587991107613745981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082F01AtanReduced * ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082F01AtanReduced * ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (19549587991107613745981 : Int) = (584512618650000000000 : Int) * 19549587991107613745981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F01AtanReduced - ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F01AtanReduced * ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (19549587991107613745981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082F01AtanRatio = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hInt35 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19549587991107613745981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 19549587991107613745981 = (584512618650000000000 : Int) * 19549587991107613745981 := rfl
  have hBridge38 : ((q11EdgeS001G026082F01AtanReduced - ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F01AtanReduced * ((q11EdgeS001G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082F01AtanDown_exact : rdn q11EdgeS001G026082F01AtanRatio = q11EdgeS001G026082F01AtanDown := by
  have hBridge1 : q11EdgeS001G026082F01AtanRatio = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hInt2 : 0 < (19549587991107613745981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32874269323 : Int) * 19549587991107613745981 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14115612261163697159137 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((32874269323 : Int)+1) * 19549587991107613745981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5433975729943916586843 rfl
  have hBridge5 : (rdn q11EdgeS001G026082F01AtanRatio) = N3.frac (32874269323) 1099511627776 := root129_rdn_cert (32874269323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32874269323 : Int) * 1099511627776 = (32874269323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082F01AtanRatio) = q11EdgeS001G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082F01AtanUp_exact : rup q11EdgeS001G026082F01AtanRatio = q11EdgeS001G026082F01AtanUp := by
  have hBridge1 : q11EdgeS001G026082F01AtanRatio = N3.frac (584512618650000000000) (19549587991107613745981) := rfl
  have hInt2 : 0 < (19549587991107613745981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32874269324 : Int)-1) * 19549587991107613745981 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14115612261163697159136 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (32874269324 : Int) * 19549587991107613745981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5433975729943916586844 rfl
  have hBridge5 : (rup q11EdgeS001G026082F01AtanRatio) = N3.frac (32874269324) 1099511627776 := root129_rup_cert (32874269324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F01AtanUp = N3.frac (8218567331) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32874269324 : Int) * 274877906944 = (8218567331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082F01AtanRatio) = q11EdgeS001G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082F01AtanH0 : Rat := ((1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G026082F01AtanH1 : Rat := ((352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G026082F01AtanH2 : Rat := ((174806245884889384148992351020059884675363425358793311052033729906894426059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G026082F01AtanH3 : Rat := ((144588134607577466764197901711383904213971326973199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082F01AtanH4 : Rat := ((13288457557509230671862975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F01AtanP1 : Rat := ((1080717583521138878329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082F01AtanP2 : Rat := ((1167950495331769787261681648120008265832241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082F01AtanP3 : Rat := ((1262224636987267438682867236923715553493786156231525530424405289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082F01AtanP4 : Rat := ((1364108359545726399626722742648020445351360396368197774172941816694397822636355082081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082F01AtanP5 : Rat := ((1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082F01AtanP6 : Rat := ((1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082F01AtanH6_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 6 0 = q11EdgeS001G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082F01AtanH5_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 5 1 = q11EdgeS001G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1080717583521138878329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH6)) = q11EdgeS001G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 5 0 q11EdgeS001G026082F01AtanH6 q11EdgeS001G026082F01AtanH5 q11EdgeS001G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea9d4c167f279ad4 : q11EdgeS001G026082F01AtanH4 = N3.frac (13288457557509230671862975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanH4_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 4 2 = q11EdgeS001G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH4 = N3.frac (13288457557509230671862975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea9d4c167f279ad4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1080717583521138878329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1080717583521138878329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH5) = N3.frac (-1080717583521138878329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1080717583521138878329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288457557509230671862975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH5)) = N3.frac (13288457557509230671862975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288457557509230671862975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288457557509230671862975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH5)) = q11EdgeS001G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 4 1 q11EdgeS001G026082F01AtanH5 q11EdgeS001G026082F01AtanH4 q11EdgeS001G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ec4830ae48922c0 : q11EdgeS001G026082F01AtanH3 = N3.frac (144588134607577466764197901711383904213971326973199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanH3_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 3 3 = q11EdgeS001G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH3 = N3.frac (144588134607577466764197901711383904213971326973199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ec4830ae48922c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH4 = N3.frac (13288457557509230671862975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea9d4c167f279ad4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1080717583521138878329 : Int) * (13288457557509230671862975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14361069740274591138128103932587818852284968775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH4) = N3.frac (-14361069740274591138128103932587818852284968775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14361069740274591138128103932587818852284968775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144588134607577466764197901711383904213971326973199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH4)) = N3.frac (144588134607577466764197901711383904213971326973199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144588134607577466764197901711383904213971326973199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144588134607577466764197901711383904213971326973199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH4)) = q11EdgeS001G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 3 2 q11EdgeS001G026082F01AtanH4 q11EdgeS001G026082F01AtanH3 q11EdgeS001G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_472143f4c13a6736 : q11EdgeS001G026082F01AtanH2 = N3.frac (174806245884889384148992351020059884675363425358793311052033729906894426059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanH2_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 2 4 = q11EdgeS001G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH2 = N3.frac (174806245884889384148992351020059884675363425358793311052033729906894426059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_472143f4c13a6736
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH3 = N3.frac (144588134607577466764197901711383904213971326973199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ec4830ae48922c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1080717583521138878329 : Int) * (144588134607577466764197901711383904213971326973199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-22322705634132895950820310697809678311496086378593160401056804214986353 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH3) = N3.frac (-22322705634132895950820310697809678311496086378593160401056804214986353) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-22322705634132895950820310697809678311496086378593160401056804214986353 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174806245884889384148992351020059884675363425358793311052033729906894426059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH3)) = N3.frac (174806245884889384148992351020059884675363425358793311052033729906894426059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174806245884889384148992351020059884675363425358793311052033729906894426059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174806245884889384148992351020059884675363425358793311052033729906894426059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH3)) = q11EdgeS001G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 2 3 q11EdgeS001G026082F01AtanH3 q11EdgeS001G026082F01AtanH2 q11EdgeS001G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a69855bbbd25be2b : q11EdgeS001G026082F01AtanH1 = N3.frac (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanH1_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 1 5 = q11EdgeS001G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH1 = N3.frac (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a69855bbbd25be2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH2 = N3.frac (174806245884889384148992351020059884675363425358793311052033729906894426059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_472143f4c13a6736
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1080717583521138878329 : Int) * (174806245884889384148992351020059884675363425358793311052033729906894426059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-188916183637119682365212151185532169107812147978484006708633940318058616124607798197209487975411 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH2) = N3.frac (-188916183637119682365212151185532169107812147978484006708633940318058616124607798197209487975411) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-188916183637119682365212151185532169107812147978484006708633940318058616124607798197209487975411 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH2)) = N3.frac (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH2)) = q11EdgeS001G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 1 4 q11EdgeS001G026082F01AtanH2 q11EdgeS001G026082F01AtanH1 q11EdgeS001G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d232e4cd0fde335 : q11EdgeS001G026082F01AtanH0 = N3.frac (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanH0_exact : hsum (-q11EdgeS001G026082F01AtanDown ^ 2) 0 6 = q11EdgeS001G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge8 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (-1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F01AtanH0 = N3.frac (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d232e4cd0fde335
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F01AtanH1 = N3.frac (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a69855bbbd25be2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1080717583521138878329 : Int) * (352248944743313043912813369366790566740338434040869223034553231350348196137681082955591534856559629 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-380681628360864448185932587800202422337343145972371295250897231506192929333887532155368989508040346542091697964964379941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH1) = N3.frac (-380681628360864448185932587800202422337343145972371295250897231506192929333887532155368989508040346542091697964964379941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-380681628360864448185932587800202422337343145972371295250897231506192929333887532155368989508040346542091697964964379941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH1)) = N3.frac (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F01AtanDown ^ 2)) * q11EdgeS001G026082F01AtanH1)) = q11EdgeS001G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F01AtanDown ^ 2) 0 5 q11EdgeS001G026082F01AtanH1 q11EdgeS001G026082F01AtanH0 q11EdgeS001G026082F01AtanH1_exact hBridge33
theorem q11EdgeS001G026082F01AtanP0_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cb974e1b1a24ab7 : q11EdgeS001G026082F01AtanP1 = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP1_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP1 = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cb974e1b1a24ab7
  have hBridge2 : q11EdgeS001G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP0 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1080717583521138878329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1080717583521138878329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP0 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 0 q11EdgeS001G026082F01AtanP0 q11EdgeS001G026082F01AtanP1 q11EdgeS001G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2911f1378ef8c72e : q11EdgeS001G026082F01AtanP2 = N3.frac (1167950495331769787261681648120008265832241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP2_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP2 = N3.frac (1167950495331769787261681648120008265832241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2911f1378ef8c72e
  have hBridge2 : q11EdgeS001G026082F01AtanP1 = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cb974e1b1a24ab7
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1080717583521138878329 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1167950495331769787261681648120008265832241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP1 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1167950495331769787261681648120008265832241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1167950495331769787261681648120008265832241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1167950495331769787261681648120008265832241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP1 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 1 q11EdgeS001G026082F01AtanP1 q11EdgeS001G026082F01AtanP2 q11EdgeS001G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed1ca0bb45df3cfa : q11EdgeS001G026082F01AtanP3 = N3.frac (1262224636987267438682867236923715553493786156231525530424405289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP3_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP3 = N3.frac (1262224636987267438682867236923715553493786156231525530424405289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed1ca0bb45df3cfa
  have hBridge2 : q11EdgeS001G026082F01AtanP2 = N3.frac (1167950495331769787261681648120008265832241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2911f1378ef8c72e
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1167950495331769787261681648120008265832241 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1262224636987267438682867236923715553493786156231525530424405289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP2 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1262224636987267438682867236923715553493786156231525530424405289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1262224636987267438682867236923715553493786156231525530424405289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1262224636987267438682867236923715553493786156231525530424405289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP2 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 2 q11EdgeS001G026082F01AtanP2 q11EdgeS001G026082F01AtanP3 q11EdgeS001G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9388a8d129bd11a0 : q11EdgeS001G026082F01AtanP4 = N3.frac (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP4_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP4 = N3.frac (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9388a8d129bd11a0
  have hBridge2 : q11EdgeS001G026082F01AtanP3 = N3.frac (1262224636987267438682867236923715553493786156231525530424405289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed1ca0bb45df3cfa
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1262224636987267438682867236923715553493786156231525530424405289 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP3 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP3 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 3 q11EdgeS001G026082F01AtanP3 q11EdgeS001G026082F01AtanP4 q11EdgeS001G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fab9589c58e564e : q11EdgeS001G026082F01AtanP5 = N3.frac (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP5_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP5 = N3.frac (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fab9589c58e564e
  have hBridge2 : q11EdgeS001G026082F01AtanP4 = N3.frac (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9388a8d129bd11a0
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364108359545726399626722742648020445351360396368197774172941816694397822636355082081 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP4 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP4 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 4 q11EdgeS001G026082F01AtanP4 q11EdgeS001G026082F01AtanP5 q11EdgeS001G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7e3431f813ada048 : q11EdgeS001G026082F01AtanP6 = N3.frac (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanP6_exact : (q11EdgeS001G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G026082F01AtanP6 = N3.frac (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7e3431f813ada048
  have hBridge2 : q11EdgeS001G026082F01AtanP5 = N3.frac (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fab9589c58e564e
  have hBridge3 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32874269323 : Int) * (32874269323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1080717583521138878329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F01AtanDown ^ 2) = (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanDown) := pow_two q11EdgeS001G026082F01AtanDown
  have hBridge10 : (q11EdgeS001G026082F01AtanDown ^ 2) = N3.frac (1080717583521138878329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1474215889989242312996756000532693569832569699467627675827716937457320008534322360103154903355651067122649 : Int) * (1080717583521138878329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F01AtanP5 * (q11EdgeS001G026082F01AtanDown ^ 2)) = N3.frac (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F01AtanP5 * (q11EdgeS001G026082F01AtanDown ^ 2)) = q11EdgeS001G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F01AtanDown ^ 2) 5 q11EdgeS001G026082F01AtanP5 q11EdgeS001G026082F01AtanP6 q11EdgeS001G026082F01AtanP5_exact hBridge19
def q11EdgeS001G026082F01AtanSeries : QI := ⟨((660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Rat) / (6435 * 2 ^ 520)), ((660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G026082F01AtanShifted : QI := ⟨((660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Rat) / (6435 * 2 ^ 520)), ((660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G026082F01AtanPositive : QI := ⟨((649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Rat) / (122737884521484375 * 2 ^ 520)), ((649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G026082F01AtanValue : QI := ⟨((1694244347573 : Rat) / 1099511627776), ((1694244347575 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4f7adefcff4f9a2f : q11EdgeS001G026082F01AtanSeries.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01fbc5414fca61fb : q11EdgeS001G026082F01AtanSeries.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanSeries_exact : atser q11EdgeS001G026082F01AtanRatio = q11EdgeS001G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082F01AtanRatio q11EdgeS001G026082F01AtanDown q11EdgeS001G026082F01AtanUp q11EdgeS001G026082F01AtanH0 q11EdgeS001G026082F01AtanP6 q11EdgeS001G026082F01AtanSeries
    q11EdgeS001G026082F01AtanDown_exact q11EdgeS001G026082F01AtanUp_exact q11EdgeS001G026082F01AtanH0_exact q11EdgeS001G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01AtanDown = N3.frac (32874269323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082F01AtanUp = N3.frac (8218567331) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G026082F01AtanH0 = N3.frac (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d232e4cd0fde335
  have hBridge7 : q11EdgeS001G026082F01AtanP6 = N3.frac (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7e3431f813ada048
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32874269323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32874269323 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (32874269323 : Int) * (1277833008024658887431494057553690675370867024304493267555925484256114379969002503809519080884160186214229978428545044841179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (42007826455621856490628475360294089794775645465005498436673792333954700436594144701895463756093302926280428085920470115146030206851817 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) = N3.frac (42007826455621856490628475360294089794775645465005498436673792333954700436594144701895463756093302926280428085920470115146030206851817) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32874269323 : Int) * (1593211034217639063826965830608154268002404493763307174076709888484490676716175028111522659871379977721060387121176189331173521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) = N3.frac (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat)) = N3.frac (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((42007826455621856490628475360294089794775645465005498436673792333954700436594144701895463756093302926280428085920470115146030206851817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) - ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat))) = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((42007826455621856490628475360294089794775645465005498436673792333954700436594144701895463756093302926280428085920470115146030206851817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (52375648627246035181453261785330860286242966539560433855775804735776442814850063104545292000229069927271878935368186684607837569000196283 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (660196498365192824358010052428117473882070842386984787674510961947518568301203666304467845921081937557026378810007543773733978501798415440448156452673404543381 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) + ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat))) = N3.frac (660196498365192824358010052428117473882070842386984787674510961947518568301203666304467845921081937557026378810007543773733978501798415440448156452673404543381) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8218567331 : Int) * 1099511627776 - (32874269323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082F01AtanUp - q11EdgeS001G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((660196498365192824358010052428117473882070842386984787674510961947518568301203666304467845921081937557026378810007543773733978501798415440448156452673404543381 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) + ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F01AtanUp - q11EdgeS001G026082F01AtanDown)) = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082F01AtanSeries.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f7adefcff4f9a2f
  have hBridge52 : q11EdgeS001G026082F01AtanSeries.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01fbc5414fca61fb
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) - ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat))) = q11EdgeS001G026082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanH0) + ((q11EdgeS001G026082F01AtanDown * q11EdgeS001G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F01AtanUp - q11EdgeS001G026082F01AtanDown)) = q11EdgeS001G026082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_357fcdf48f50cce8 : q11EdgeS001G026082F01AtanShifted.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38c6878ec8e3b531 : q11EdgeS001G026082F01AtanShifted.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanShifted_exact : atanS q11EdgeS001G026082F01AtanReduced = q11EdgeS001G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082F01AtanReduced q11EdgeS001G026082F01AtanRatio q11EdgeS001G026082F01AtanIndex q11EdgeS001G026082F01AtanSeries q11EdgeS001G026082F01AtanShifted
    q11EdgeS001G026082F01AtanIndex_exact q11EdgeS001G026082F01AtanRatio_exact q11EdgeS001G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01AtanSeries.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f7adefcff4f9a2f
  have hBridge5 : q11EdgeS001G026082F01AtanSeries.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01fbc5414fca61fb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082F01AtanSeries.lo) = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082F01AtanSeries.hi) = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082F01AtanShifted.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_357fcdf48f50cce8
  have hBridge17 : q11EdgeS001G026082F01AtanShifted.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c6878ec8e3b531
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082F01AtanSeries.lo) = q11EdgeS001G026082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082F01AtanSeries.hi) = q11EdgeS001G026082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ff2bd521fbe2ea6 : q11EdgeS001G026082F01AtanPositive.lo = N3.frac (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_512a25dc11fc532c : q11EdgeS001G026082F01AtanPositive.hi = N3.frac (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F01AtanPositive_exact : atanP q11EdgeS001G026082F01AtanMagnitude = q11EdgeS001G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082F01AtanMagnitude q11EdgeS001G026082F01AtanReduced q11EdgeS001G026082F01AtanShifted q11EdgeS001G026082F01AtanPositive
    q11EdgeS001G026082F01AtanReduced_exact q11EdgeS001G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01AtanMagnitude = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (19549587991107613745981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18965075372457613745980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082F01AtanShifted.lo = N3.frac (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_357fcdf48f50cce8
  have hBridge24 : q11EdgeS001G026082F01AtanShifted.hi = N3.frac (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c6878ec8e3b531
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (660196498385281276279293462437058052055789867564477016722560051303297243336392933443773037686556107330239949644421030075500230120130623163944376568619381825941 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F01AtanShifted.hi) = N3.frac (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (660196498365192824306158160287143899052432113219507235991130425073353738783985619616049167534380375083526539729780764545734818355783910622686397259363210223211 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F01AtanShifted.lo) = N3.frac (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082F01AtanPositive.lo = N3.frac (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ff2bd521fbe2ea6
  have hBridge46 : q11EdgeS001G026082F01AtanPositive.hi = N3.frac (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512a25dc11fc532c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F01AtanShifted.hi) = q11EdgeS001G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F01AtanShifted.lo) = q11EdgeS001G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082F01AtanValue_exact : atanI q11EdgeS001G026082F01AtanArgument = q11EdgeS001G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082F01AtanArgument q11EdgeS001G026082F01AtanMagnitude q11EdgeS001G026082F01AtanPositive q11EdgeS001G026082F01AtanValue
    q11EdgeS001G026082F01AtanMagnitude_exact q11EdgeS001G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01AtanArgument = N3.frac (19549587991107613745981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (19549587991107613745981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19549587991107613745981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F01AtanPositive.lo = N3.frac (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ff2bd521fbe2ea6
  have hBridge10 : q11EdgeS001G026082F01AtanPositive.hi = N3.frac (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512a25dc11fc532c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1694244347573 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120574107960656986518004107348100904873822056943881818339795047824295988623526787347104290996466788263569416055180968809076807002666935476496450999486833508587535535676850176 rfl
  have hInt13 : (649161264784472251223096306071326321627322170666458944883563101770149180132481783912524644683695324607340286111734392582251694508847171387232049702459460023935594373241281151 : Int) * 1099511627776 < ((1694244347573 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300711263275576472152693406633611106016459774381860620066704551249676430973754827866372569885877076761749700192036012329809453914788514609466930501265857691412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G026082F01AtanPositive.lo) = N3.frac (1694244347573) 1099511627776 := root129_rdn_cert (1694244347573 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1694244347575 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120574111364110801021111749230231330140904342569050491508906936061493567891206856037065798080960278737609934431529200588559471887881638999553522868719975523696921888300204031 rfl
  have hInt17 : (649161264784855408039265524792854667437127641771084488365661712965160298646085771505743854280616969275637769329618101835237890381609034348904454550390398994693360804670825857 : Int) * 1099511627776 ≤ (1694244347575 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300711259872122657649585764751480680749377488756691946897592663012478851706074759176411062801383586287709181815687780550326789029573811086409858632032715676303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G026082F01AtanPositive.hi) = N3.frac (1694244347575) 1099511627776 := root129_rup_cert (1694244347575 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082F01AtanValue.lo = N3.frac (1694244347573) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082F01AtanValue.hi = N3.frac (1694244347575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694244347573 : Int) * 1099511627776 = (1694244347573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082F01AtanPositive.lo) = q11EdgeS001G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694244347575 : Int) * 1099511627776 = (1694244347575 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082F01AtanPositive.hi) = q11EdgeS001G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082F01 : EV := ⟨⟨((436749315381 : Rat) / 274877906944), ((1746997261529 : Rat) / 1099511627776)⟩, ⟨((2993663286935 : Rat) / 2199023255552), ((2993663286937 : Rat) / 2199023255552)⟩, ⟨((1694244347573 : Rat) / 1099511627776), ((1694244347575 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082F01AtU_exact : edge q11EdgeS001G026082F01U q11EdgeS001G026082Y = q11EdgeS001G026082F01 := by
  refine q11Edge082_exact q11EdgeS001G026082F01U q11EdgeS001G026082Y q11EdgeS001G026082F01LogArgument q11EdgeS001G026082F01AtanArgument q11EdgeS001G026082F01LogValue q11EdgeS001G026082F01AtanValue q11EdgeS001G026082F01
    q11EdgeS001G026082F01LogArgument_exact q11EdgeS001G026082F01AtanArgument_exact q11EdgeS001G026082F01LogValue_exact q11EdgeS001G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F01U = N3.frac (19549587991107613745981) (5013030071942223845000) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (5013030071942223845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013030071942223844999 rfl
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (19549587991107613745981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19549587991107613745981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082F01LogValue.lo = N3.frac (2993663286935) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082F01LogValue.hi = N3.frac (2993663286937) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993663286935 : Int) * (2199023255552 : Int) = (2993663286935 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) = N3.frac (2993663286935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993663286937 : Int) * (2199023255552 : Int) = (2993663286937 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) = N3.frac (2993663286937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082F01AtanValue.lo = N3.frac (1694244347573) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082F01AtanValue.hi = N3.frac (1694244347575) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993663286935 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794640031383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (794640031383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19549587991107613745981 : Int) * (794640031383 : Int) * (11023769708982465851282623037440000 : Int) = (15534885214778474112036584030121723 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (15534885214778474112036584030121723) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1694244347573 : Int) * (8612320085142551446314549248 : Int) = (1547355000363835940681953125 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.lo) = N3.frac (1547355000363835940681953125) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15534885214778474112036584030121723 : Int) * 8612320085142551446314549248 + (1547355000363835940681953125 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (17515499615244184116109484030121723 : Int) * 11023769708982465851282623037440000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.lo)) = N3.frac (17515499615244184116109484030121723) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993663286937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794640031385 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (794640031385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19549587991107613745981 : Int) * (794640031385 : Int) * (2204753941796493170256524607488000 : Int) = (3106977042963514657603759851522737 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (3106977042963514657603759851522737) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1694244347575 : Int) * (8612320085142551446314549248 : Int) = (1547355000365662542615234375 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.hi) = N3.frac (1547355000365662542615234375) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3106977042963514657603759851522737 : Int) * 8612320085142551446314549248 + (1547355000365662542615234375 : Int) * 2204753941796493170256524607488000) * (2204753941796493170256524607488000 : Int) = (3503099923057124268513259851522737 : Int) * 2204753941796493170256524607488000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.hi)) = N3.frac (3503099923057124268513259851522737) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1746997261524 : Int) * 11023769708982465851282623037440000 ≤ (17515499615244184116109484030121723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3444314496994680815337347689218048 rfl
  have hInt80 : (17515499615244184116109484030121723 : Int) * 1099511627776 < ((1746997261524 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7579455211987785035945275348221951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.lo))) = N3.frac (1746997261524) 1099511627776 := root129_rdn_cert (1746997261524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2204753941796493170256524607488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1746997261529 : Int)-1) * 2204753941796493170256524607488000 < (3503099923057124268513259851522737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981989594624092231751548023078911 rfl
  have hInt84 : (3503099923057124268513259851522737 : Int) * 1099511627776 ≤ (1746997261529 : Int) * 2204753941796493170256524607488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1222764347172400938504976584409088 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.hi))) = N3.frac (1746997261529) 1099511627776 := root129_rup_cert (1746997261529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082F01.g.lo = N3.frac (436749315381) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1746997261524 : Int) * 274877906944 = (436749315381 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.lo))) = q11EdgeS001G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082F01.g.hi = N3.frac (1746997261529) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1746997261529 : Int) * 1099511627776 = (1746997261529 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F01AtanValue.hi))) = q11EdgeS001G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082F01.l.lo = N3.frac (2993663286935) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993663286935 : Int) * 2199023255552 = (2993663286935 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.lo) = q11EdgeS001G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082F01.l.hi = N3.frac (2993663286937) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993663286937 : Int) * 2199023255552 = (2993663286937 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F01LogValue.hi) = q11EdgeS001G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082F01.a.lo = N3.frac (1694244347573) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694244347573 : Int) * 1099511627776 = (1694244347573 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082F01AtanValue.lo = q11EdgeS001G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082F01.a.hi = N3.frac (1694244347575) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694244347575 : Int) * 1099511627776 = (1694244347575 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082F01AtanValue.hi = q11EdgeS001G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082F01_exact : edge (q11EdgeS001G026082X + frequencyEdge 1) q11EdgeS001G026082Y = q11EdgeS001G026082F01 := by
  rw [q11EdgeS001G026082F01U_exact]
  exact q11EdgeS001G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
