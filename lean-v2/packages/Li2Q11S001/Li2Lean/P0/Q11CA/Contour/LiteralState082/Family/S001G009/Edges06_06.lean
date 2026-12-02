/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P06U : Rat := ((7023702426724227595521 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082P06LogArgument : Rat := ((49521551160911840519520994478006129179261441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082P06AtanArgument : Rat := ((7023702426724227595521 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082P06U_exact : q11EdgeS001G009082X - pinnedEdge 6 = q11EdgeS001G009082P06U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (32 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (7023702426724227595521 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 6) = N3.frac (7023702426724227595521) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P06U = N3.frac (7023702426724227595521) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7023702426724227595521 : Int) * 5007214026496063645000 = (7023702426724227595521 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 6) = q11EdgeS001G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P06LogArgument_exact : q11EdgeS001G009082P06U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P06LogArgument := by
  have hBridge1 : q11EdgeS001G009082P06U = N3.frac (7023702426724227595521) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7023702426724227595521 : Int) * (7023702426724227595521 : Int) * (25072192307138922358311448679890686025000000 : Int) = (49332395779171803715798494478006129179261441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082P06U * q11EdgeS001G009082P06U) = N3.frac (49332395779171803715798494478006129179261441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06U ^ 2) = (q11EdgeS001G009082P06U * q11EdgeS001G009082P06U) := pow_two q11EdgeS001G009082P06U
  have hBridge8 : (q11EdgeS001G009082P06U ^ 2) = N3.frac (49332395779171803715798494478006129179261441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49332395779171803715798494478006129179261441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P06U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P06LogArgument = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 = (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P06U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P06AtanArgument_exact : q11EdgeS001G009082P06U / q11EdgeS001G009082Y = q11EdgeS001G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P06U = N3.frac (7023702426724227595521) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7023702426724227595521 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (7023702426724227595521 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P06U / q11EdgeS001G009082Y) = N3.frac (7023702426724227595521) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P06AtanArgument = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7023702426724227595521 : Int) * 434919971650000000000 = (7023702426724227595521 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P06U / q11EdgeS001G009082Y) = q11EdgeS001G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P06LogK : Int := 1
def q11EdgeS001G009082P06LogDown : Rat := ((542927405987 : Rat) / 549755813888)
def q11EdgeS001G009082P06LogUp : Rat := ((1085854811975 : Rat) / 1099511627776)
def q11EdgeS001G009082P06LogY : Rat := ((-6828407901 : Rat) / 1092683219875)
theorem q11EdgeS001G009082P06LogK_exact : logRed q11EdgeS001G009082P06LogArgument = q11EdgeS001G009082P06LogK := by
  have hBridge1 : q11EdgeS001G009082P06LogArgument = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3998715669388459414783248777213718843188161 : Int) * 49521551160911840519520994478006129179261441 + (-7898096830693841229967559439106764746346631 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P06LogArgument.num = (49521551160911840519520994478006129179261441 : Int) ∧ q11EdgeS001G009082P06LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (3998715669388459414783248777213718843188161) (-7898096830693841229967559439106764746346631) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49521551160911840519520994478006129179261441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49521551160911840519520994478006129179261441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49521551160911840519520994478006129179261441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50144384614277844716622897359781372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49521551160911840519520994478006129179261441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P06LogArgument / pow2z (1 : Int)) = N3.frac (49521551160911840519520994478006129179261441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50144384614277844716622897359781372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50144384614277844716622897359781372049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49521551160911840519520994478006129179261441 : Int) * 3 ≤ (4 : Int) * 50144384614277844716622897359781372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52012884974375857307928606005107100662215677 rfl
  have hBridge42 : (q11EdgeS001G009082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50144384614277844716622897359781372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50144384614277844716622897359781372049999999 rfl
  have hInt45 : (2 : Int) * 50144384614277844716622897359781372050000000 ≤ (49521551160911840519520994478006129179261441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48275884254179832125317188714455643437784323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49521551160911840519520994478006129179261441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G009082P06LogDown_exact : rdn (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK) = q11EdgeS001G009082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogArgument = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50144384614277844716622897359781372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49521551160911840519520994478006129179261441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK) = N3.frac (49521551160911840519520994478006129179261441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50144384614277844716622897359781372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085854811974 : Int) * 50144384614277844716622897359781372050000000 ≤ (49521551160911840519520994478006129179261441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38032683488116617450323747694188968681385216 rfl
  have hInt18 : (49521551160911840519520994478006129179261441 : Int) * 1099511627776 < ((1085854811974 : Int)+1) * 50144384614277844716622897359781372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12111701126161227266299149665592403368614783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK)) = N3.frac (1085854811974) 1099511627776 := root129_rdn_cert (1085854811974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P06LogDown = N3.frac (542927405987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085854811974 : Int) * 549755813888 = (542927405987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK)) = q11EdgeS001G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P06LogUp_exact : rup (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK) = q11EdgeS001G009082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogArgument = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50144384614277844716622897359781372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49521551160911840519520994478006129179261441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (49521551160911840519520994478006129179261441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK) = N3.frac (49521551160911840519520994478006129179261441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50144384614277844716622897359781372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085854811975 : Int)-1) * 50144384614277844716622897359781372050000000 < (49521551160911840519520994478006129179261441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38032683488116617450323747694188968681385215 rfl
  have hInt18 : (49521551160911840519520994478006129179261441 : Int) * 1099511627776 ≤ (1085854811975 : Int) * 50144384614277844716622897359781372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12111701126161227266299149665592403368614784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK)) = N3.frac (1085854811975) 1099511627776 := root129_rup_cert (1085854811975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P06LogUp = N3.frac (1085854811975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085854811975 : Int) * 1099511627776 = (1085854811975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P06LogArgument / pow2z q11EdgeS001G009082P06LogK)) = q11EdgeS001G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P06LogY_exact : logCoordinate q11EdgeS001G009082P06LogDown = q11EdgeS001G009082P06LogY := by
  have hBridge1 : q11EdgeS001G009082P06LogDown = N3.frac (542927405987) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542927405987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6828407901 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P06LogDown - (1 : Rat)) = N3.frac (-6828407901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542927405987 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092683219875 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P06LogDown + (1 : Rat)) = N3.frac (1092683219875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6828407901 : Int) * 549755813888 * (1092683219875 : Int) = (-6828407901 : Int) * 549755813888 * (1092683219875 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P06LogDown - (1 : Rat)) / (q11EdgeS001G009082P06LogDown + (1 : Rat))) = N3.frac (-6828407901) (1092683219875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P06LogDown = ((q11EdgeS001G009082P06LogDown - (1 : Rat)) / (q11EdgeS001G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P06LogDown = N3.frac (-6828407901) (1092683219875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt23 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6828407901 : Int) * 1092683219875 = (-6828407901 : Int) * 1092683219875 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P06LogDown = q11EdgeS001G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P06LogH0 : Rat := ((26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876 : Rat) / 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875)
def q11EdgeS001G009082P06LogH1 : Rat := ((22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603 : Rat) / 67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625)
def q11EdgeS001G009082P06LogH2 : Rat := ((3744556932898849223523876268036510448789602547049223818086910336392831776 : Rat) / 18722262395975271147932352866167219812735963608927507536483196258544921875)
def q11EdgeS001G009082P06LogH3 : Rat := ((15681332798336655139818998132452578881952379391207 : Rat) / 109765995419488787644587378338237451637987548828125)
def q11EdgeS001G009082P06LogH4 : Rat := ((13133942453350535498204084 : Rat) / 118201705280643361906546875)
def q11EdgeS001G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P06LogP1 : Rat := ((46627154462439225801 : Rat) / 1193956618996397595015625)
def q11EdgeS001G009082P06LogP2 : Rat := ((2174091533264166207978038267428264091601 : Rat) / 1425532408045308930449186731665421449843994140625)
def q11EdgeS001G009082P06LogP3 : Rat := ((101371701736989605924178078546420819752027775379334986597401 : Rat) / 1702023854179570104357486624197019982975996691720682503316654205322265625)
def q11EdgeS001G009082P06LogP4 : Rat := ((4726673995010933121209323879769053461646652220565154083932952723088829718743201 : Rat) / 2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625)
def q11EdgeS001G009082P06LogP5 : Rat := ((220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001 : Rat) / 2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625)
def q11EdgeS001G009082P06LogP6 : Rat := ((10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801 : Rat) / 2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625)
theorem q11EdgeS001G009082P06LogH6_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 6 0 = q11EdgeS001G009082P06LogH6 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P06LogH5_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 5 1 = q11EdgeS001G009082P06LogH5 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193956618996397595015625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH6)) = q11EdgeS001G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 5 0 q11EdgeS001G009082P06LogH6 q11EdgeS001G009082P06LogH5 q11EdgeS001G009082P06LogH6_exact hBridge32
theorem q11EdgeS001G009082P06LogH4_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 4 2 = q11EdgeS001G009082P06LogH4 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH4 = N3.frac (13133942453350535498204084) (118201705280643361906546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13133522808960373545171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (1 : Int) * (13133522808960373545171875 : Int) = (46627154462439225801 : Int) * 1193956618996397595015625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH5) = N3.frac (46627154462439225801) (13133522808960373545171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13133522808960373545171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118201705280643361906546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13133522808960373545171875 + (46627154462439225801 : Int) * 9) * (118201705280643361906546875 : Int) = (13133942453350535498204084 : Int) * 9 * 13133522808960373545171875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH5)) = N3.frac (13133942453350535498204084) (118201705280643361906546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118201705280643361906546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118201705280643361906546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13133942453350535498204084 : Int) * 118201705280643361906546875 = (13133942453350535498204084 : Int) * 118201705280643361906546875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH5)) = q11EdgeS001G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 4 1 q11EdgeS001G009082P06LogH5 q11EdgeS001G009082P06LogH4 q11EdgeS001G009082P06LogH5_exact hBridge32
theorem q11EdgeS001G009082P06LogH3_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 3 3 = q11EdgeS001G009082P06LogH3 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH3 = N3.frac (15681332798336655139818998132452578881952379391207) (109765995419488787644587378338237451637987548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH4 = N3.frac (13133942453350535498204084) (118201705280643361906546875) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118201705280643361906546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15680856488498398234941054048319635948283935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (13133942453350535498204084 : Int) * (15680856488498398234941054048319635948283935546875 : Int) = (68044262608129268277726304706133381206263476 : Int) * 1193956618996397595015625 * 118201705280643361906546875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH4) = N3.frac (68044262608129268277726304706133381206263476) (15680856488498398234941054048319635948283935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15680856488498398234941054048319635948283935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109765995419488787644587378338237451637987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15680856488498398234941054048319635948283935546875 + (68044262608129268277726304706133381206263476 : Int) * 7) * (109765995419488787644587378338237451637987548828125 : Int) = (15681332798336655139818998132452578881952379391207 : Int) * 7 * 15680856488498398234941054048319635948283935546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH4)) = N3.frac (15681332798336655139818998132452578881952379391207) (109765995419488787644587378338237451637987548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109765995419488787644587378338237451637987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109765995419488787644587378338237451637987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15681332798336655139818998132452578881952379391207 : Int) * 109765995419488787644587378338237451637987548828125 = (15681332798336655139818998132452578881952379391207 : Int) * 109765995419488787644587378338237451637987548828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH4)) = q11EdgeS001G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 3 2 q11EdgeS001G009082P06LogH4 q11EdgeS001G009082P06LogH3 q11EdgeS001G009082P06LogH4_exact hBridge32
theorem q11EdgeS001G009082P06LogH2_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 2 4 = q11EdgeS001G009082P06LogH2 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH2 = N3.frac (3744556932898849223523876268036510448789602547049223818086910336392831776) (18722262395975271147932352866167219812735963608927507536483196258544921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH3 = N3.frac (15681332798336655139818998132452578881952379391207) (109765995419488787644587378338237451637987548828125) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109765995419488787644587378338237451637987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (15681332798336655139818998132452578881952379391207 : Int) * (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) = (104453703794993937405694803066486242409825263722310790271084683847401 : Int) * 1193956618996397595015625 * 109765995419488787644587378338237451637987548828125 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH3) = N3.frac (104453703794993937405694803066486242409825263722310790271084683847401) (18722262395975271147932352866167219812735963608927507536483196258544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18722262395975271147932352866167219812735963608927507536483196258544921875 + (104453703794993937405694803066486242409825263722310790271084683847401 : Int) * 5) * (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) = (3744556932898849223523876268036510448789602547049223818086910336392831776 : Int) * 5 * 18722262395975271147932352866167219812735963608927507536483196258544921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH3)) = N3.frac (3744556932898849223523876268036510448789602547049223818086910336392831776) (18722262395975271147932352866167219812735963608927507536483196258544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3744556932898849223523876268036510448789602547049223818086910336392831776 : Int) * 18722262395975271147932352866167219812735963608927507536483196258544921875 = (3744556932898849223523876268036510448789602547049223818086910336392831776 : Int) * 18722262395975271147932352866167219812735963608927507536483196258544921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH3)) = q11EdgeS001G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 2 3 q11EdgeS001G009082P06LogH3 q11EdgeS001G009082P06LogH2 q11EdgeS001G009082P06LogH3_exact hBridge32
theorem q11EdgeS001G009082P06LogH1_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 1 5 = q11EdgeS001G009082P06LogH1 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH1 = N3.frac (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603) (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH2 = N3.frac (3744556932898849223523876268036510448789602547049223818086910336392831776) (18722262395975271147932352866167219812735963608927507536483196258544921875) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18722262395975271147932352866167219812735963608927507536483196258544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (3744556932898849223523876268036510448789602547049223818086910336392831776 : Int) * (22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875 : Int) = (174598034503672318185539142996894988747642965899967263942347093113260448609251105499471852576 : Int) * 1193956618996397595015625 * 18722262395975271147932352866167219812735963608927507536483196258544921875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH2) = N3.frac (174598034503672318185539142996894988747642965899967263942347093113260448609251105499471852576) (22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875 + (174598034503672318185539142996894988747642965899967263942347093113260448609251105499471852576 : Int) * 3) * (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 : Int) = (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603 : Int) * 3 * 22353569110262028776019522922081419620303642140266488824945877088768272338133927047252655029296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH2)) = N3.frac (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603) (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603 : Int) * 67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 = (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603 : Int) * 67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH2)) = q11EdgeS001G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 1 4 q11EdgeS001G009082P06LogH2 q11EdgeS001G009082P06LogH1 q11EdgeS001G009082P06LogH2_exact hBridge32
theorem q11EdgeS001G009082P06LogH0_exact : hsum (q11EdgeS001G009082P06LogY ^ 2) 0 6 = q11EdgeS001G009082P06LogH0 := by
  have hBridge1 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt2 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge6 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge8 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P06LogH0 = N3.frac (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876) (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P06LogH1 = N3.frac (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603) (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625) := rfl
  have hInt19 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46627154462439225801 : Int) * (22354092904365539792974079539510410305269885069164188726737704130047612119479754800569153444854603 : Int) * (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) = (347435914239856237466186093221130715806264891610359000263733207008333961307555632256446575397126184963465586110404001 : Int) * 1193956618996397595015625 * 67060707330786086328058568766244258860910926420799466474837631266304817014401781141757965087890625 := rfl
  have hBridge23 : ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH1) = N3.frac (347435914239856237466186093221130715806264891610359000263733207008333961307555632256446575397126184963465586110404001) (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 + (347435914239856237466186093221130715806264891610359000263733207008333961307555632256446575397126184963465586110404001 : Int) * 1) * (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) = (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876 : Int) * 1 * 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH1)) = N3.frac (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876) (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876 : Int) * 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 = (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876 : Int) * 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P06LogY ^ 2) * q11EdgeS001G009082P06LogH1)) = q11EdgeS001G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 0 5 q11EdgeS001G009082P06LogH1 q11EdgeS001G009082P06LogH0 q11EdgeS001G009082P06LogH1_exact hBridge32
theorem q11EdgeS001G009082P06LogP0_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P06LogP0 := by
  have hBridge1 : q11EdgeS001G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P06LogP1_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P06LogP1 := by
  have hBridge1 : q11EdgeS001G009082P06LogP1 = N3.frac (46627154462439225801) (1193956618996397595015625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46627154462439225801 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP0 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46627154462439225801 : Int) * 1193956618996397595015625 = (46627154462439225801 : Int) * 1193956618996397595015625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP0 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 0 q11EdgeS001G009082P06LogP0 q11EdgeS001G009082P06LogP1 q11EdgeS001G009082P06LogP0_exact hBridge19
theorem q11EdgeS001G009082P06LogP2_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P06LogP2 := by
  have hBridge1 : q11EdgeS001G009082P06LogP2 = N3.frac (2174091533264166207978038267428264091601) (1425532408045308930449186731665421449843994140625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP1 = N3.frac (46627154462439225801) (1193956618996397595015625) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425532408045308930449186731665421449843994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46627154462439225801 : Int) * (46627154462439225801 : Int) * (1425532408045308930449186731665421449843994140625 : Int) = (2174091533264166207978038267428264091601 : Int) * 1193956618996397595015625 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP1 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (2174091533264166207978038267428264091601) (1425532408045308930449186731665421449843994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425532408045308930449186731665421449843994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425532408045308930449186731665421449843994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2174091533264166207978038267428264091601 : Int) * 1425532408045308930449186731665421449843994140625 = (2174091533264166207978038267428264091601 : Int) * 1425532408045308930449186731665421449843994140625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP1 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 1 q11EdgeS001G009082P06LogP1 q11EdgeS001G009082P06LogP2 q11EdgeS001G009082P06LogP1_exact hBridge19
theorem q11EdgeS001G009082P06LogP3_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P06LogP3 := by
  have hBridge1 : q11EdgeS001G009082P06LogP3 = N3.frac (101371701736989605924178078546420819752027775379334986597401) (1702023854179570104357486624197019982975996691720682503316654205322265625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP2 = N3.frac (2174091533264166207978038267428264091601) (1425532408045308930449186731665421449843994140625) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (1425532408045308930449186731665421449843994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1702023854179570104357486624197019982975996691720682503316654205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2174091533264166207978038267428264091601 : Int) * (46627154462439225801 : Int) * (1702023854179570104357486624197019982975996691720682503316654205322265625 : Int) = (101371701736989605924178078546420819752027775379334986597401 : Int) * 1425532408045308930449186731665421449843994140625 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP2 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (101371701736989605924178078546420819752027775379334986597401) (1702023854179570104357486624197019982975996691720682503316654205322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1702023854179570104357486624197019982975996691720682503316654205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1702023854179570104357486624197019982975996691720682503316654205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101371701736989605924178078546420819752027775379334986597401 : Int) * 1702023854179570104357486624197019982975996691720682503316654205322265625 = (101371701736989605924178078546420819752027775379334986597401 : Int) * 1702023854179570104357486624197019982975996691720682503316654205322265625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP2 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 2 q11EdgeS001G009082P06LogP2 q11EdgeS001G009082P06LogP3 q11EdgeS001G009082P06LogP2_exact hBridge19
theorem q11EdgeS001G009082P06LogP4_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P06LogP4 := by
  have hBridge1 : q11EdgeS001G009082P06LogP4 = N3.frac (4726673995010933121209323879769053461646652220565154083932952723088829718743201) (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP3 = N3.frac (101371701736989605924178078546420819752027775379334986597401) (1702023854179570104357486624197019982975996691720682503316654205322265625) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (1702023854179570104357486624197019982975996691720682503316654205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101371701736989605924178078546420819752027775379334986597401 : Int) * (46627154462439225801 : Int) * (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 : Int) = (4726673995010933121209323879769053461646652220565154083932952723088829718743201 : Int) * 1702023854179570104357486624197019982975996691720682503316654205322265625 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP3 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (4726673995010933121209323879769053461646652220565154083932952723088829718743201) (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4726673995010933121209323879769053461646652220565154083932952723088829718743201 : Int) * 2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 = (4726673995010933121209323879769053461646652220565154083932952723088829718743201 : Int) * 2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP3 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 3 q11EdgeS001G009082P06LogP3 q11EdgeS001G009082P06LogP4 q11EdgeS001G009082P06LogP3_exact hBridge19
theorem q11EdgeS001G009082P06LogP5_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P06LogP5 := by
  have hBridge1 : q11EdgeS001G009082P06LogP5 = N3.frac (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001) (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP4 = N3.frac (4726673995010933121209323879769053461646652220565154083932952723088829718743201) (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4726673995010933121209323879769053461646652220565154083932952723088829718743201 : Int) * (46627154462439225801 : Int) * (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 : Int) = (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001 : Int) * 2032142646387457161456320265643765420027603830933317165904170644433479303466720640659332275390625 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP4 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001) (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001 : Int) * 2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 = (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001 : Int) * 2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP4 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 4 q11EdgeS001G009082P06LogP4 q11EdgeS001G009082P06LogP5 q11EdgeS001G009082P06LogP4_exact hBridge19
theorem q11EdgeS001G009082P06LogP6_exact : (q11EdgeS001G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P06LogP6 := by
  have hBridge1 : q11EdgeS001G009082P06LogP6 = N3.frac (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801) (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625) := rfl
  have hBridge2 : q11EdgeS001G009082P06LogP5 = N3.frac (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001) (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625) := rfl
  have hBridge3 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hInt4 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge8 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge10 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge9.trans hBridge8
  have hInt11 : (2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220391358458969473192903459880497368013494236155190306006918057546410249432749071966680449172529001 : Int) * (46627154462439225801 : Int) * (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 : Int) = (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801 : Int) * 2426290163399160315701418081783299982066471332035340272366963634060142186440493033448198376670120657421648502349853515625 * 1193956618996397595015625 := rfl
  have hBridge15 : (q11EdgeS001G009082P06LogP5 * (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801) (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801 : Int) * 2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 = (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801 : Int) * 2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 := rfl
  have hBridge19 : (q11EdgeS001G009082P06LogP5 * (q11EdgeS001G009082P06LogY ^ 2)) = q11EdgeS001G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06LogY ^ 2) 5 q11EdgeS001G009082P06LogP5 q11EdgeS001G009082P06LogP6 q11EdgeS001G009082P06LogP5_exact hBridge19
def q11EdgeS001G009082P06LogPositive : QI := ⟨((93547630721 : Rat) / 137438953472), ((374190522885 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082P06LogPositive_exact : logPos q11EdgeS001G009082P06LogArgument q11EdgeS001G009082P06LogK = q11EdgeS001G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P06LogArgument q11EdgeS001G009082P06LogK q11EdgeS001G009082P06LogDown q11EdgeS001G009082P06LogUp q11EdgeS001G009082P06LogY q11EdgeS001G009082P06LogH0 q11EdgeS001G009082P06LogP6 q11EdgeS001G009082P06LogPositive
    q11EdgeS001G009082P06LogDown_exact q11EdgeS001G009082P06LogUp_exact q11EdgeS001G009082P06LogY_exact q11EdgeS001G009082P06LogH0_exact q11EdgeS001G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06LogDown = N3.frac (542927405987) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P06LogUp = N3.frac (1085854811975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P06LogY = N3.frac (-6828407901) (1092683219875) := rfl
  have hBridge7 : q11EdgeS001G009082P06LogH0 = N3.frac (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876) (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875) := rfl
  have hBridge8 : q11EdgeS001G009082P06LogP6 = N3.frac (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801) (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542927405987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542927405986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092683219875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092683219874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6828407901 : Int) * 1 < (0 : Int) * 1092683219875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6828407900 rfl
  have hBridge16 : q11EdgeS001G009082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P06LogY) = N3.frac (6828407901) (1092683219875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6828407901) (1092683219875))
  have hInt18 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6828407901 : Int) * (26689539233305003328953065085709520933446990917280353355036863707868572384806730923562438589946724357823096991434499075876 : Int) * (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) = (-182247060574749367074254411689426134932874327944232402281605578289069915542004693796434782734419511774028386656600662813688876896276 : Int) * 1092683219875 * 26689191797390763472715598899616299802731184652388742996036599974661564050845423367930182143371327231638133525848388671875 := rfl
  have hBridge22 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0) = N3.frac (-182247060574749367074254411689426134932874327944232402281605578289069915542004693796434782734419511774028386656600662813688876896276) (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-182247060574749367074254411689426134932874327944232402281605578289069915542004693796434782734419511774028386656600662813688876896276 : Int) * (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) = (-364494121149498734148508823378852269865748655888464804563211156578139831084009387592869565468839023548056773313201325627377753792552 : Int) * 1 * 29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) = N3.frac (-364494121149498734148508823378852269865748655888464804563211156578139831084009387592869565468839023548056773313201325627377753792552) (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3165377848158703593254336917215773034080213844208768278872085600559601688470039327396342840913760094122295938676494935632671582568946178071200847625732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6828407901 : Int) * (10276221913053181486860896938599871889431336670298882185873761332256799129287924996359272427729621682400396299659954801 : Int) * (3165377848158703593254336917215773034080213844208768278872085600559601688470039327396342840913760094122295938676494935632671582568946178071200847625732421875 : Int) = (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 1092683219875 * 2896885200196278518195668578117481850178772833613309155670706872407576687707336087177910402807319485031728476900616260259994305670261383056640625 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) = N3.frac (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701) (3165377848158703593254336917215773034080213844208768278872085600559601688470039327396342840913760094122295938676494935632671582568946178071200847625732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092683219875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6828407901 : Int) * (-6828407901 : Int) * (1193956618996397595015625 : Int) = (46627154462439225801 : Int) * 1092683219875 * 1092683219875 := rfl
  have hBridge37 : (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) = N3.frac (46627154462439225801) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P06LogY ^ 2) = (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogY) := pow_two q11EdgeS001G009082P06LogY
  have hBridge39 : (q11EdgeS001G009082P06LogY ^ 2) = N3.frac (46627154462439225801) (1193956618996397595015625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193956618996397595015625 - (46627154462439225801 : Int) * 1) * (1193956618996397595015625 : Int) = (1193909991841935155789824 : Int) * 1 * 1193956618996397595015625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2)) = N3.frac (1193909991841935155789824) (1193956618996397595015625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3165377848158703593254336917215773034080213844208768278872085600559601688470039327396342840913760094122295938676494935632671582568946178071200847625732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193956618996397595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3165254231806559960901379307766768849220358263674872835239475969973288816449139968548616655310270792210974285254263402069248000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193909991841935155789824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 1193956618996397595015625 * (3165254231806559960901379307766768849220358263674872835239475969973288816449139968548616655310270792210974285254263402069248000000000000000000000000000000000 : Int) = (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 3165377848158703593254336917215773034080213844208768278872085600559601688470039327396342840913760094122295938676494935632671582568946178071200847625732421875 * (1193909991841935155789824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))) = N3.frac (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701) (3165254231806559960901379307766768849220358263674872835239475969973288816449139968548616655310270792210974285254263402069248000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3165254231806559960901379307766768849220358263674872835239475969973288816449139968548616655310270792210974285254263402069248000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * (1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 : Int) = (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 1 * 3165254231806559960901379307766768849220358263674872835239475969973288816449139968548616655310270792210974285254263402069248000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2)))) = N3.frac (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701) (1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G009082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G009082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G009082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085854811975 : Int) * 549755813888 - (542927405987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085854811974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542927405987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085854811974 : Int) = (1 : Int) * 1099511627776 * (542927405987 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) / q11EdgeS001G009082P06LogDown) = N3.frac (1) (1085854811974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-364494121149498734148508823378852269865748655888464804563211156578139831084009387592869565468839023548056773313201325627377753792552 : Int) * 1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 - (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625) * (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Int) = (-43517317320803135801623576317782152841367594038545193035742723113410546449904850630222832461858334780744041901046652294668986208024679162107649045893681027 : Int) * 29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 * 1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) = N3.frac (-43517317320803135801623576317782152841367594038545193035742723113410546449904850630222832461858334780744041901046652294668986208024679162107649045893681027) (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43517317320803135801623576317782152841367594038545193035742723113410546449904850630222832461858334780744041901046652294668986208024679162107649045893681027 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000) * (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Int) = (2369868433864564727071680027717009449842961707924694383715510904815740330471672378563907066646168993953931164434007314508688806613771885200451608554106318973 : Int) * 3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogK : Rat) * L2.lo)) = N3.frac (2369868433864564727071680027717009449842961707924694383715510904815740330471672378563907066646168993953931164434007314508688806613771885200451608554106318973) (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-364494121149498734148508823378852269865748655888464804563211156578139831084009387592869565468839023548056773313201325627377753792552 : Int) * 1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 + (70170234903521679498067876343482077087380737716459919149488542469770613335399587549035052080120400187843778738129198976451282701 : Int) * 29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625) * (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) = (-217586586604015679008117880045165596329361021235232685622107919644676502487406031862366227974338180524929283426462115710696126907560263571695867747540185713 : Int) * 29162832029034378054951417315771745370481638165045314307113126423660541220481325421577518238614210727218625711859203875064849853515625 * 1582627115903279980450689653883384424610179131837436417619737984986644408224569984274308327655135396105487142627131701034624000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) = N3.frac (-217586586604015679008117880045165596329361021235232685622107919644676502487406031862366227974338180524929283426462115710696126907560263571695867747540185713) (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085854811974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-217586586604015679008117880045165596329361021235232685622107919644676502487406031862366227974338180524929283426462115710696126907560263571695867747540185713 : Int) * 1085854811974 + (1 : Int) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000) * (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) = (-217586586587983242550717051090833893514629789060249256542123910005368754882678292323469944062093847268776763818877299777960126907560263571695867747540185713 : Int) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 * 1085854811974 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) / q11EdgeS001G009082P06LogDown)) = N3.frac (-217586586587983242550717051090833893514629789060249256542123910005368754882678292323469944062093847268776763818877299777960126907560263571695867747540185713) (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-217586586587983242550717051090833893514629789060249256542123910005368754882678292323469944062093847268776763818877299777960126907560263571695867747540185713 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000) * (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Int) = (11849342169338856071833209867358060199691974306948665855884856200090597430319024971482032639968513066231616659460599023595989195770321006952481284252459814287 : Int) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) / q11EdgeS001G009082P06LogDown)) + ((q11EdgeS001G009082P06LogK : Rat) * L2.hi)) = N3.frac (11849342169338856071833209867358060199691974306948665855884856200090597430319024971482032639968513066231616659460599023595989195770321006952481284252459814287) (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748381045768 : Int) * 3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 ≤ (2369868433864564727071680027717009449842961707924694383715510904815740330471672378563907066646168993953931164434007314508688806613771885200451608554106318973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308450824127499020014421659965663328033579567338933816025591474883663760496750274591456991940916027874314822914210722662489635892752171643004542970702594048 rfl
  have hInt115 : (2369868433864564727071680027717009449842961707924694383715510904815740330471672378563907066646168993953931164434007314508688806613771885200451608554106318973 : Int) * 1099511627776 < ((748381045768 : Int)+1) * 3481779654987215956991517238543445734142394090042360118763423566970617698094053965403478320841297871432071713779689742276172800000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3173328830859716936977095578577782406108814522703426302737832092086953937597303690812021328900381843557756890865479019613683164107247828356995457029297405951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogK : Rat) * L2.lo))) = N3.frac (748381045768) 1099511627776 := root129_rdn_cert (748381045768 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748381045770 : Int)-1) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 < (11849342169338856071833209867358060199691974306948665855884856200090597430319024971482032639968513066231616659460599023595989195770321006952481284252459814287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1761206171334775418211054506188096720163986930120628608443338304755757628519428202289314310812037456321417585040861251570368584370109930597045738726030835711 rfl
  have hInt119 : (11849342169338856071833209867358060199691974306948665855884856200090597430319024971482032639968513066231616659460599023595989195770321006952481284252459814287 : Int) * 1099511627776 ≤ (748381045770 : Int) * 17408898274936079784957586192717228670711970450211800593817117834853088490470269827017391604206489357160358568898448711380864000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15647692103601304366746531686529131950547983520091171985373779530097330861950841624728077293394451900838940983857587459810495415629890069402954261273969164288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) / q11EdgeS001G009082P06LogDown)) + ((q11EdgeS001G009082P06LogK : Rat) * L2.hi))) = N3.frac (748381045770) 1099511627776 := root129_rup_cert (748381045770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P06LogPositive.lo = N3.frac (93547630721) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G009082P06LogPositive.hi = N3.frac (374190522885) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748381045768 : Int) * 137438953472 = (93547630721 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogK : Rat) * L2.lo))) = q11EdgeS001G009082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748381045770 : Int) * 549755813888 = (374190522885 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P06LogY * q11EdgeS001G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P06LogY) * q11EdgeS001G009082P06LogP6) / ((1 : Rat) - (q11EdgeS001G009082P06LogY ^ 2))))) + ((q11EdgeS001G009082P06LogUp - q11EdgeS001G009082P06LogDown) / q11EdgeS001G009082P06LogDown)) + ((q11EdgeS001G009082P06LogK : Rat) * L2.hi))) = q11EdgeS001G009082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P06LogValue : QI := ⟨((93547630721 : Rat) / 137438953472), ((374190522885 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082P06LogValue_exact : logI q11EdgeS001G009082P06LogArgument = q11EdgeS001G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P06LogArgument q11EdgeS001G009082P06LogK q11EdgeS001G009082P06LogPositive q11EdgeS001G009082P06LogValue q11EdgeS001G009082P06LogK_exact q11EdgeS001G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06LogArgument = N3.frac (49521551160911840519520994478006129179261441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (49521551160911840519520994478006129179261441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49521551160911840519520994478006129179261440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P06LogPositive.lo = N3.frac (93547630721) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G009082P06LogPositive.hi = N3.frac (374190522885) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082P06LogValue.lo = N3.frac (93547630721) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G009082P06LogValue.hi = N3.frac (374190522885) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93547630721 : Int) * 137438953472 = (93547630721 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G009082P06LogPositive.lo = q11EdgeS001G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374190522885 : Int) * 549755813888 = (374190522885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082P06LogPositive.hi = q11EdgeS001G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P06AtanMagnitude : Rat := ((7023702426724227595521 : Rat) / 434919971650000000000)
def q11EdgeS001G009082P06AtanReduced : Rat := ((434919971650000000000 : Rat) / 7023702426724227595521)
def q11EdgeS001G009082P06AtanRatio : Rat := ((434919971650000000000 : Rat) / 7023702426724227595521)
def q11EdgeS001G009082P06AtanDown : Rat := ((265951907 : Rat) / 4294967296)
def q11EdgeS001G009082P06AtanUp : Rat := ((68083688193 : Rat) / 1099511627776)
def q11EdgeS001G009082P06AtanIndex : Nat := 0
theorem q11EdgeS001G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P06AtanArgument = q11EdgeS001G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P06AtanArgument = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (7023702426724227595521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023702426724227595521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P06AtanMagnitude = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7023702426724227595521 : Int) * 434919971650000000000 = (7023702426724227595521 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P06AtanArgument = q11EdgeS001G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P06AtanMagnitude = q11EdgeS001G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P06AtanMagnitude = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (7023702426724227595521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6588782455074227595520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (7023702426724227595521 : Int) = (434919971650000000000 : Int) * 1 * (7023702426724227595521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P06AtanMagnitude) = N3.frac (434919971650000000000) (7023702426724227595521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P06AtanReduced = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hInt14 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 7023702426724227595521 = (434919971650000000000 : Int) * 7023702426724227595521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P06AtanMagnitude) = q11EdgeS001G009082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P06AtanIndex_exact : atIdx q11EdgeS001G009082P06AtanReduced = q11EdgeS001G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P06AtanReduced = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7023702426724227595521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7023702426724227595520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 7023702426724227595521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3544342653524227595520 rfl
  have hBridge13 : q11EdgeS001G009082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P06AtanIndex]
theorem q11EdgeS001G009082P06AtanRatio_exact : (q11EdgeS001G009082P06AtanReduced - (q11EdgeS001G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P06AtanReduced * ((q11EdgeS001G009082P06AtanIndex : Rat) / 4)) = q11EdgeS001G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P06AtanReduced = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 7023702426724227595521) * (7023702426724227595521 : Int) = (434919971650000000000 : Int) * 7023702426724227595521 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P06AtanReduced - ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (7023702426724227595521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7023702426724227595521 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P06AtanReduced * ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P06AtanReduced * ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (7023702426724227595521 : Int) = (434919971650000000000 : Int) * 7023702426724227595521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P06AtanReduced - ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P06AtanReduced * ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (7023702426724227595521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P06AtanRatio = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hInt35 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7023702426724227595521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 7023702426724227595521 = (434919971650000000000 : Int) * 7023702426724227595521 := rfl
  have hBridge38 : ((q11EdgeS001G009082P06AtanReduced - ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P06AtanReduced * ((q11EdgeS001G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P06AtanDown_exact : rdn q11EdgeS001G009082P06AtanRatio = q11EdgeS001G009082P06AtanDown := by
  have hBridge1 : q11EdgeS001G009082P06AtanRatio = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hInt2 : 0 < (7023702426724227595521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68083688192 : Int) * 7023702426724227595521 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6697232964906340211968 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((68083688192 : Int)+1) * 7023702426724227595521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326469461817887383552 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P06AtanRatio) = N3.frac (68083688192) 1099511627776 := root129_rdn_cert (68083688192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68083688192 : Int) * 4294967296 = (265951907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P06AtanRatio) = q11EdgeS001G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P06AtanUp_exact : rup q11EdgeS001G009082P06AtanRatio = q11EdgeS001G009082P06AtanUp := by
  have hBridge1 : q11EdgeS001G009082P06AtanRatio = N3.frac (434919971650000000000) (7023702426724227595521) := rfl
  have hInt2 : 0 < (7023702426724227595521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68083688193 : Int)-1) * 7023702426724227595521 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6697232964906340211967 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (68083688193 : Int) * 7023702426724227595521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326469461817887383553 rfl
  have hBridge5 : (rup q11EdgeS001G009082P06AtanRatio) = N3.frac (68083688193) 1099511627776 := root129_rup_cert (68083688193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P06AtanUp = N3.frac (68083688193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68083688193 : Int) * 1099511627776 = (68083688193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P06AtanRatio) = q11EdgeS001G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P06AtanH0 : Rat := ((7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082P06AtanH1 : Rat := ((133433023691630779434353582155008949745542939979984383586408717137298209909823003 : Rat) / (3465 * 2 ^ 256))
def q11EdgeS001G009082P06AtanH2 : Rat := ((4338153105711508281356255960540791760402000535000482091117373 : Rat) / (3465 * 2 ^ 192))
def q11EdgeS001G009082P06AtanH3 : Rat := ((33587804066943893180730455745230088675439 : Rat) / (693 * 2 ^ 128))
def q11EdgeS001G009082P06AtanH4 : Rat := ((202277611059272637935 : Rat) / (99 * 2 ^ 64))
def q11EdgeS001G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P06AtanP1 : Rat := ((70730416836936649 : Rat) / (1 * 2 ^ 64))
def q11EdgeS001G009082P06AtanP2 : Rat := ((5002791865926811399294922439349201 : Rat) / (1 * 2 ^ 128))
def q11EdgeS001G009082P06AtanP3 : Rat := ((353849554025439455738914782603797105101442025767449 : Rat) / (1 * 2 ^ 192))
def q11EdgeS001G009082P06AtanP4 : Rat := ((25027926453783467283422788800627289472406160501916081142364419338401 : Rat) / (1 * 2 ^ 256))
def q11EdgeS001G009082P06AtanP5 : Rat := ((1770235670640298312526872235537511354367441002251883153718993633906116562728129958249 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082P06AtanP6 : Rat := ((125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS001G009082P06AtanH6_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 6 0 = q11EdgeS001G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P06AtanH5_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 5 1 = q11EdgeS001G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-70730416836936649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH6)) = q11EdgeS001G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 5 0 q11EdgeS001G009082P06AtanH6 q11EdgeS001G009082P06AtanH5 q11EdgeS001G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_848f3f071f03807f : q11EdgeS001G009082P06AtanH4 = N3.frac (202277611059272637935) (((99 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanH4_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 4 2 = q11EdgeS001G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH4 = N3.frac (202277611059272637935) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_848f3f071f03807f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-70730416836936649 : Int) * (1 : Int) * (((11 * 2 ^ 64 : Nat) : Int) : Int) = (-70730416836936649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH5) = N3.frac (-70730416836936649) (((11 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 64 : Nat) : Int) + (-70730416836936649 : Int) * 9) * (((99 * 2 ^ 64 : Nat) : Int) : Int) = (202277611059272637935 : Int) * 9 * ((11 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH5)) = N3.frac (202277611059272637935) (((99 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (202277611059272637935 : Int) * ((99 * 2 ^ 64 : Nat) : Int) = (202277611059272637935 : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH5)) = q11EdgeS001G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 4 1 q11EdgeS001G009082P06AtanH5 q11EdgeS001G009082P06AtanH4 q11EdgeS001G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d91d5abaf0fb570 : q11EdgeS001G009082P06AtanH3 = N3.frac (33587804066943893180730455745230088675439) (((693 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanH3_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 3 3 = q11EdgeS001G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH3 = N3.frac (33587804066943893180730455745230088675439) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_6d91d5abaf0fb570
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH4 = N3.frac (202277611059272637935) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_848f3f071f03807f
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-70730416836936649 : Int) * (202277611059272637935 : Int) * (((99 * 2 ^ 128 : Nat) : Int) : Int) = (-14307179747002100306232912930709179815 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH4) = N3.frac (-14307179747002100306232912930709179815) (((99 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 128 : Nat) : Int) + (-14307179747002100306232912930709179815 : Int) * 7) * (((693 * 2 ^ 128 : Nat) : Int) : Int) = (33587804066943893180730455745230088675439 : Int) * 7 * ((99 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH4)) = N3.frac (33587804066943893180730455745230088675439) (((693 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (33587804066943893180730455745230088675439 : Int) * ((693 * 2 ^ 128 : Nat) : Int) = (33587804066943893180730455745230088675439 : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH4)) = q11EdgeS001G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 3 2 q11EdgeS001G009082P06AtanH4 q11EdgeS001G009082P06AtanH3 q11EdgeS001G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a9f960655e126ce3 : q11EdgeS001G009082P06AtanH2 = N3.frac (4338153105711508281356255960540791760402000535000482091117373) (((3465 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanH2_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 2 4 = q11EdgeS001G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH2 = N3.frac (4338153105711508281356255960540791760402000535000482091117373) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_a9f960655e126ce3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH3 = N3.frac (33587804066943893180730455745230088675439) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_6d91d5abaf0fb570
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-70730416836936649 : Int) * (33587804066943893180730455745230088675439 : Int) * (((693 * 2 ^ 192 : Nat) : Int) : Int) = (-2375679382292297596389221948424213191386357602618765263911 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH3) = N3.frac (-2375679382292297596389221948424213191386357602618765263911) (((693 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 192 : Nat) : Int) + (-2375679382292297596389221948424213191386357602618765263911 : Int) * 5) * (((3465 * 2 ^ 192 : Nat) : Int) : Int) = (4338153105711508281356255960540791760402000535000482091117373 : Int) * 5 * ((693 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH3)) = N3.frac (4338153105711508281356255960540791760402000535000482091117373) (((3465 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4338153105711508281356255960540791760402000535000482091117373 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) = (4338153105711508281356255960540791760402000535000482091117373 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH3)) = q11EdgeS001G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 2 3 q11EdgeS001G009082P06AtanH3 q11EdgeS001G009082P06AtanH2 q11EdgeS001G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a389ae87428029ec : q11EdgeS001G009082P06AtanH1 = N3.frac (133433023691630779434353582155008949745542939979984383586408717137298209909823003) (((3465 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanH1_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 1 5 = q11EdgeS001G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH1 = N3.frac (133433023691630779434353582155008949745542939979984383586408717137298209909823003) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_a389ae87428029ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH2 = N3.frac (4338153105711508281356255960540791760402000535000482091117373) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_a9f960655e126ce3
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70730416836936649 : Int) * (4338153105711508281356255960540791760402000535000482091117373 : Int) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (-306839377469426279870905530025583824983892308830467879164792391841454824303077 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH2) = N3.frac (-306839377469426279870905530025583824983892308830467879164792391841454824303077) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) + (-306839377469426279870905530025583824983892308830467879164792391841454824303077 : Int) * 3) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (133433023691630779434353582155008949745542939979984383586408717137298209909823003 : Int) * 3 * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH2)) = N3.frac (133433023691630779434353582155008949745542939979984383586408717137298209909823003) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (133433023691630779434353582155008949745542939979984383586408717137298209909823003 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) = (133433023691630779434353582155008949745542939979984383586408717137298209909823003 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH2)) = q11EdgeS001G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 1 4 q11EdgeS001G009082P06AtanH2 q11EdgeS001G009082P06AtanH1 q11EdgeS001G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc56a45a07e99f8f : q11EdgeS001G009082P06AtanH0 = N3.frac (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanH0_exact : hsum (-q11EdgeS001G009082P06AtanDown ^ 2) 0 6 = q11EdgeS001G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge8 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (-70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P06AtanH0 = N3.frac (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc56a45a07e99f8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P06AtanH1 = N3.frac (133433023691630779434353582155008949745542939979984383586408717137298209909823003) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_a389ae87428029ec
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70730416836936649 : Int) * (133433023691630779434353582155008949745542939979984383586408717137298209909823003 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9437773385521888462207147441959962029184735255691437997026517580286945168256340204185104313936947 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH1) = N3.frac (-9437773385521888462207147441959962029184735255691437997026517580286945168256340204185104313936947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9437773385521888462207147441959962029184735255691437997026517580286945168256340204185104313936947 : Int) * 1) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893 : Int) * 1 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH1)) = N3.frac (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P06AtanDown ^ 2)) * q11EdgeS001G009082P06AtanH1)) = q11EdgeS001G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P06AtanDown ^ 2) 0 5 q11EdgeS001G009082P06AtanH1 q11EdgeS001G009082P06AtanH0 q11EdgeS001G009082P06AtanH1_exact hBridge33
theorem q11EdgeS001G009082P06AtanP0_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_600dbe01f5902200 : q11EdgeS001G009082P06AtanP1 = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP1_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP1 = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_600dbe01f5902200
  have hBridge2 : q11EdgeS001G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP0 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70730416836936649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (70730416836936649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP0 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 0 q11EdgeS001G009082P06AtanP0 q11EdgeS001G009082P06AtanP1 q11EdgeS001G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb4162f63ac59cf6 : q11EdgeS001G009082P06AtanP2 = N3.frac (5002791865926811399294922439349201) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP2_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP2 = N3.frac (5002791865926811399294922439349201) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_fb4162f63ac59cf6
  have hBridge2 : q11EdgeS001G009082P06AtanP1 = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_600dbe01f5902200
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70730416836936649 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (5002791865926811399294922439349201 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP1 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (5002791865926811399294922439349201) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5002791865926811399294922439349201 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (5002791865926811399294922439349201 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP1 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 1 q11EdgeS001G009082P06AtanP1 q11EdgeS001G009082P06AtanP2 q11EdgeS001G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ddc31261c17e047 : q11EdgeS001G009082P06AtanP3 = N3.frac (353849554025439455738914782603797105101442025767449) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP3_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP3 = N3.frac (353849554025439455738914782603797105101442025767449) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_3ddc31261c17e047
  have hBridge2 : q11EdgeS001G009082P06AtanP2 = N3.frac (5002791865926811399294922439349201) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_fb4162f63ac59cf6
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5002791865926811399294922439349201 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (353849554025439455738914782603797105101442025767449 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP2 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (353849554025439455738914782603797105101442025767449) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353849554025439455738914782603797105101442025767449 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (353849554025439455738914782603797105101442025767449 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP2 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 2 q11EdgeS001G009082P06AtanP2 q11EdgeS001G009082P06AtanP3 q11EdgeS001G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4401592bbefc3b1 : q11EdgeS001G009082P06AtanP4 = N3.frac (25027926453783467283422788800627289472406160501916081142364419338401) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP4_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP4 = N3.frac (25027926453783467283422788800627289472406160501916081142364419338401) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_a4401592bbefc3b1
  have hBridge2 : q11EdgeS001G009082P06AtanP3 = N3.frac (353849554025439455738914782603797105101442025767449) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_3ddc31261c17e047
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353849554025439455738914782603797105101442025767449 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (25027926453783467283422788800627289472406160501916081142364419338401 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP3 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (25027926453783467283422788800627289472406160501916081142364419338401) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25027926453783467283422788800627289472406160501916081142364419338401 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (25027926453783467283422788800627289472406160501916081142364419338401 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP3 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 3 q11EdgeS001G009082P06AtanP3 q11EdgeS001G009082P06AtanP4 q11EdgeS001G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e65b33037bcafb2d : q11EdgeS001G009082P06AtanP5 = N3.frac (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP5_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP5 = N3.frac (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e65b33037bcafb2d
  have hBridge2 : q11EdgeS001G009082P06AtanP4 = N3.frac (25027926453783467283422788800627289472406160501916081142364419338401) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_a4401592bbefc3b1
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25027926453783467283422788800627289472406160501916081142364419338401 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP4 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP4 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 4 q11EdgeS001G009082P06AtanP4 q11EdgeS001G009082P06AtanP5 q11EdgeS001G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_69a87e67fe7bd5c4 : q11EdgeS001G009082P06AtanP6 = N3.frac (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanP6_exact : (q11EdgeS001G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P06AtanP6 = N3.frac (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_69a87e67fe7bd5c4
  have hBridge2 : q11EdgeS001G009082P06AtanP5 = N3.frac (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e65b33037bcafb2d
  have hBridge3 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (265951907 : Int) * (265951907 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (70730416836936649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P06AtanDown ^ 2) = (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanDown) := pow_two q11EdgeS001G009082P06AtanDown
  have hBridge10 : (q11EdgeS001G009082P06AtanDown ^ 2) = N3.frac (70730416836936649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1770235670640298312526872235537511354367441002251883153718993633906116562728129958249 : Int) * (70730416836936649 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P06AtanP5 * (q11EdgeS001G009082P06AtanDown ^ 2)) = N3.frac (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P06AtanP5 * (q11EdgeS001G009082P06AtanDown ^ 2)) = q11EdgeS001G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P06AtanDown ^ 2) 5 q11EdgeS001G009082P06AtanP5 q11EdgeS001G009082P06AtanP6 q11EdgeS001G009082P06AtanP5_exact hBridge19
def q11EdgeS001G009082P06AtanSeries : QI := ⟨((36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Rat) / (3465 * 2 ^ 416)), ((36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Rat) / (3465 * 2 ^ 416))⟩
def q11EdgeS001G009082P06AtanShifted : QI := ⟨((36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Rat) / (3465 * 2 ^ 416)), ((36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Rat) / (3465 * 2 ^ 416))⟩
def q11EdgeS001G009082P06AtanPositive : QI := ⟨((16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Rat) / (66089630126953125 * 2 ^ 416)), ((16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Rat) / (66089630126953125 * 2 ^ 416))⟩
def q11EdgeS001G009082P06AtanValue : QI := ⟨((1659111956183 : Rat) / 1099511627776), ((1659111956185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ea6695a4f38dbad : q11EdgeS001G009082P06AtanSeries.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1c992e4358781f9 : q11EdgeS001G009082P06AtanSeries.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanSeries_exact : atser q11EdgeS001G009082P06AtanRatio = q11EdgeS001G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P06AtanRatio q11EdgeS001G009082P06AtanDown q11EdgeS001G009082P06AtanUp q11EdgeS001G009082P06AtanH0 q11EdgeS001G009082P06AtanP6 q11EdgeS001G009082P06AtanSeries
    q11EdgeS001G009082P06AtanDown_exact q11EdgeS001G009082P06AtanUp_exact q11EdgeS001G009082P06AtanH0_exact q11EdgeS001G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06AtanDown = N3.frac (265951907) (4294967296) := rfl
  have hBridge5 : q11EdgeS001G009082P06AtanUp = N3.frac (68083688193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P06AtanH0 = N3.frac (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc56a45a07e99f8f
  have hBridge7 : q11EdgeS001G009082P06AtanP6 = N3.frac (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_69a87e67fe7bd5c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt10 : (0 : Int) * 4294967296 ≤ (265951907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265951907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (265951907 : Int) * (7391757306080431547036543064435538115069186434710110409869472653523704404661663165625378526921298893 : Int) * (((3465 * 2 ^ 352 : Nat) : Int) : Int) = (1965851951633273465317328826674255240273835569249684855685337873288979456124069008689726266831570279510338951 : Int) * 4294967296 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) = N3.frac (1965851951633273465317328826674255240273835569249684855685337873288979456124069008689726266831570279510338951) (((3465 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (265951907 : Int) * (125209506884002396135082638445013332961035985668470219375828907440657749039968703462093786877427967601 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (33299707130330065044694657297042810541413477084154324615710047639569417691507095906061344832903543238620165107 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) = N3.frac (33299707130330065044694657297042810541413477084154324615710047639569417691507095906061344832903543238620165107) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33299707130330065044694657297042810541413477084154324615710047639569417691507095906061344832903543238620165107 : Int) * 1 * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (2561515933102312695745742869003293118570267468011871124285388279966878283962084300466257294838734095278474239 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat)) = N3.frac (2561515933102312695745742869003293118570267468011871124285388279966878283962084300466257294838734095278474239) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1965851951633273465317328826674255240273835569249684855685337873288979456124069008689726266831570279510338951 : Int) * ((1 * 2 ^ 416 : Nat) : Int) - (2561515933102312695745742869003293118570267468011871124285388279966878283962084300466257294838734095278474239 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((3465 * 2 ^ 416 : Nat) : Int) : Int) = (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((1 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) - ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat))) = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1965851951633273465317328826674255240273835569249684855685337873288979456124069008689726266831570279510338951 : Int) * ((1 * 2 ^ 416 : Nat) : Int) + (2561515933102312695745742869003293118570267468011871124285388279966878283962084300466257294838734095278474239 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((3465 * 2 ^ 416 : Nat) : Int) : Int) = (36263567838581452270681457823844683535979709991776629325387537225071610722844022232007081698901099973649812894438060254303032951 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((1 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) + ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat))) = N3.frac (36263567838581452270681457823844683535979709991776629325387537225071610722844022232007081698901099973649812894438060254303032951) (((3465 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68083688193 : Int) * 4294967296 - (265951907 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge43 : (q11EdgeS001G009082P06AtanUp - q11EdgeS001G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((36263567838581452270681457823844683535979709991776629325387537225071610722844022232007081698901099973649812894438060254303032951 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 416 : Nat) : Int)) * (((3465 * 2 ^ 416 : Nat) : Int) : Int) = (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) + ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P06AtanUp - q11EdgeS001G009082P06AtanDown)) = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P06AtanSeries.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_1ea6695a4f38dbad
  have hBridge52 : q11EdgeS001G009082P06AtanSeries.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c1c992e4358781f9
  have hInt53 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) = (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) - ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat))) = q11EdgeS001G009082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) = (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanH0) + ((q11EdgeS001G009082P06AtanDown * q11EdgeS001G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P06AtanUp - q11EdgeS001G009082P06AtanDown)) = q11EdgeS001G009082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44f0d5715cc7e99c : q11EdgeS001G009082P06AtanShifted.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a3aec7eaa898a7e : q11EdgeS001G009082P06AtanShifted.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanShifted_exact : atanS q11EdgeS001G009082P06AtanReduced = q11EdgeS001G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P06AtanReduced q11EdgeS001G009082P06AtanRatio q11EdgeS001G009082P06AtanIndex q11EdgeS001G009082P06AtanSeries q11EdgeS001G009082P06AtanShifted
    q11EdgeS001G009082P06AtanIndex_exact q11EdgeS001G009082P06AtanRatio_exact q11EdgeS001G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06AtanSeries.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_1ea6695a4f38dbad
  have hBridge5 : q11EdgeS001G009082P06AtanSeries.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c1c992e4358781f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) + (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * 1) * (((3465 * 2 ^ 416 : Nat) : Int) : Int) = (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * 1 * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P06AtanSeries.lo) = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) + (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * 1) * (((3465 * 2 ^ 416 : Nat) : Int) : Int) = (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * 1 * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P06AtanSeries.hi) = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P06AtanShifted.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_44f0d5715cc7e99c
  have hBridge17 : q11EdgeS001G009082P06AtanShifted.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_3a3aec7eaa898a7e
  have hInt18 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) = (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P06AtanSeries.lo) = q11EdgeS001G009082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) = (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P06AtanSeries.hi) = q11EdgeS001G009082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_915ae70846205e05 : q11EdgeS001G009082P06AtanPositive.lo = N3.frac (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6d892962e41c86e : q11EdgeS001G009082P06AtanPositive.hi = N3.frac (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS001G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P06AtanPositive_exact : atanP q11EdgeS001G009082P06AtanMagnitude = q11EdgeS001G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P06AtanMagnitude q11EdgeS001G009082P06AtanReduced q11EdgeS001G009082P06AtanShifted q11EdgeS001G009082P06AtanPositive
    q11EdgeS001G009082P06AtanReduced_exact q11EdgeS001G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06AtanMagnitude = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (7023702426724227595521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6588782455074227595520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P06AtanShifted.lo = N3.frac (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_44f0d5715cc7e99c
  have hBridge24 : q11EdgeS001G009082P06AtanShifted.hi = N3.frac (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191) (((3465 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_3a3aec7eaa898a7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) - (36263567839114764581113125286620257262335169452068040640122548055948332740991332489578323240965750100888782553404446840187459191 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) = (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Int) * 100000000000000000000 * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P06AtanShifted.hi) = N3.frac (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 416 : Nat) : Int) - (36263567838581434519376041424817702017981627798955317633433983902804719425103242061540573841656897742486759662010779974476556681 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) = (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Int) * 200000000000000000000 * ((3465 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P06AtanShifted.lo) = N3.frac (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P06AtanPositive.lo = N3.frac (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_915ae70846205e05
  have hBridge46 : q11EdgeS001G009082P06AtanPositive.hi = N3.frac (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b6d892962e41c86e
  have hInt47 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) = (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P06AtanShifted.hi) = q11EdgeS001G009082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) = (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P06AtanShifted.lo) = q11EdgeS001G009082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P06AtanValue_exact : atanI q11EdgeS001G009082P06AtanArgument = q11EdgeS001G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P06AtanArgument q11EdgeS001G009082P06AtanMagnitude q11EdgeS001G009082P06AtanPositive q11EdgeS001G009082P06AtanValue
    q11EdgeS001G009082P06AtanMagnitude_exact q11EdgeS001G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06AtanArgument = N3.frac (7023702426724227595521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (7023702426724227595521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023702426724227595521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P06AtanPositive.lo = N3.frac (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_915ae70846205e05
  have hBridge10 : q11EdgeS001G009082P06AtanPositive.hi = N3.frac (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003) (((66089630126953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b6d892962e41c86e
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1659111956183 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) ≤ (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10001050505046124754304653769076757747636119592967030505324244042905619587719833793719961516640592064622991936485357256911978515663993442402304 rfl
  have hInt13 : (16876694309563370677305634919372643388974203221290050742794135183099927927890306370098884952153117011848209343543646511248267285728643745201829 : Int) * 1099511627776 < ((1659111956183 : Int)+1) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1183319279417798074642546144661287433054418622224543834623549295111060425140609630519689919754004917783763677121605323772821484336006557597695 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P06AtanPositive.lo) = N3.frac (1659111956183) 1099511627776 := root129_rdn_cert (1659111956183 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1659111956185 : Int)-1) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) < (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10001422838389414011650167539414811363589138374411241657844908602282900927971454773971447308055658619301748154359648377022464124543324366307327 rfl
  have hInt17 : (16876694309573543141002477099521360617490306516183309202315152345480657476910298526410660044556531555751672746816959882850648783179918304199003 : Int) * 1099511627776 ≤ (1659111956185 : Int) * ((66089630126953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1182946946074508817297032374323233817101399840780332682102884735733779084888988650268204128338938363105007459247314203662335875456675633692672 rfl
  have hBridge18 : (rup q11EdgeS001G009082P06AtanPositive.hi) = N3.frac (1659111956185) 1099511627776 := root129_rup_cert (1659111956185 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P06AtanValue.lo = N3.frac (1659111956183) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P06AtanValue.hi = N3.frac (1659111956185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659111956183 : Int) * 1099511627776 = (1659111956183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P06AtanPositive.lo) = q11EdgeS001G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659111956185 : Int) * 1099511627776 = (1659111956185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P06AtanPositive.hi) = q11EdgeS001G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P06 : EV := ⟨⟨((-873311717155 : Rat) / 1099511627776), ((-27290991161 : Rat) / 34359738368)⟩, ⟨((93547630721 : Rat) / 274877906944), ((374190522885 : Rat) / 1099511627776)⟩, ⟨((1659111956183 : Rat) / 1099511627776), ((1659111956185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P06AtU_exact : edge q11EdgeS001G009082P06U q11EdgeS001G009082Y = q11EdgeS001G009082P06 := by
  refine q11Edge082_exact q11EdgeS001G009082P06U q11EdgeS001G009082Y q11EdgeS001G009082P06LogArgument q11EdgeS001G009082P06AtanArgument q11EdgeS001G009082P06LogValue q11EdgeS001G009082P06AtanValue q11EdgeS001G009082P06
    q11EdgeS001G009082P06LogArgument_exact q11EdgeS001G009082P06AtanArgument_exact q11EdgeS001G009082P06LogValue_exact q11EdgeS001G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P06U = N3.frac (7023702426724227595521) (5007214026496063645000) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (5007214026496063645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007214026496063644999 rfl
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (7023702426724227595521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023702426724227595521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P06LogValue.lo = N3.frac (93547630721) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G009082P06LogValue.hi = N3.frac (374190522885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93547630721 : Int) * (274877906944 : Int) = (93547630721 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) = N3.frac (93547630721) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374190522885 : Int) * (1099511627776 : Int) = (374190522885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) = N3.frac (374190522885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P06AtanValue.lo = N3.frac (1659111956183) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P06AtanValue.hi = N3.frac (1659111956185) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93547630721 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181330276223 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-181330276223) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7023702426724227595521 : Int) * (-181330276223 : Int) * (1376372511223876532992611450880000 : Int) = (-1273609901146059606942142047597183 : Int) * 5007214026496063645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273609901146059606942142047597183) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1659111956183 : Int) * (8602328195149228331203821568 : Int) = (1127470195230135003456171875 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.lo) = N3.frac (1127470195230135003456171875) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273609901146059606942142047597183 : Int) * 8602328195149228331203821568 + (1127470195230135003456171875 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (-1093214669909238006389154547597183 : Int) * 1376372511223876532992611450880000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.lo)) = N3.frac (-1093214669909238006389154547597183) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374190522885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725321104891 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-725321104891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7023702426724227595521 : Int) * (-725321104891 : Int) * (5505490044895506131970445803520000 : Int) = (-5094439604577214725341843962793211 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5094439604577214725341843962793211) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1659111956185 : Int) * (8602328195149228331203821568 : Int) = (1127470195231494128367578125 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.hi) = N3.frac (1127470195231494128367578125) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5094439604577214725341843962793211 : Int) * 8602328195149228331203821568 + (1127470195231494128367578125 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (-4372858679629058483186593962793211 : Int) * 5505490044895506131970445803520000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.hi)) = N3.frac (-4372858679629058483186593962793211) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-873311717155 : Int) * 1376372511223876532992611450880000 ≤ (-1093214669909238006389154547597183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354319078741112354717185964244992 rfl
  have hInt80 : (-1093214669909238006389154547597183 : Int) * 1099511627776 < ((-873311717155 : Int)+1) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22053432482764178275425486635007 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.lo))) = N3.frac (-873311717155) 1099511627776 := root129_rdn_cert (-873311717155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-873311717152 : Int)-1) * 5505490044895506131970445803520000 < (-4372858679629058483186593962793211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3085337845357600547036245486731263 rfl
  have hInt84 : (-4372858679629058483186593962793211 : Int) * 1099511627776 ≤ (-873311717152 : Int) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2420152199537905584934200316788736 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.hi))) = N3.frac (-873311717152) 1099511627776 := root129_rup_cert (-873311717152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P06.g.lo = N3.frac (-873311717155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-873311717155 : Int) * 1099511627776 = (-873311717155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.lo))) = q11EdgeS001G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P06.g.hi = N3.frac (-27290991161) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-873311717152 : Int) * 34359738368 = (-27290991161 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P06AtanValue.hi))) = q11EdgeS001G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P06.l.lo = N3.frac (93547630721) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93547630721 : Int) * 274877906944 = (93547630721 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.lo) = q11EdgeS001G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P06.l.hi = N3.frac (374190522885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374190522885 : Int) * 1099511627776 = (374190522885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P06LogValue.hi) = q11EdgeS001G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P06.a.lo = N3.frac (1659111956183) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659111956183 : Int) * 1099511627776 = (1659111956183 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P06AtanValue.lo = q11EdgeS001G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P06.a.hi = N3.frac (1659111956185) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659111956185 : Int) * 1099511627776 = (1659111956185 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P06AtanValue.hi = q11EdgeS001G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P06_exact : edge (q11EdgeS001G009082X - pinnedEdge 6) q11EdgeS001G009082Y = q11EdgeS001G009082P06 := by
  rw [q11EdgeS001G009082P06U_exact]
  exact q11EdgeS001G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
