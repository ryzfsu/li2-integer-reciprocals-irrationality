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
def q11EdgeS001G009082F02U : Rat := ((24548951519460450353021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082F02LogArgument : Rat := ((602840176086559590951372442905395163523826441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082F02AtanArgument : Rat := ((24548951519460450353021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082F02U_exact : q11EdgeS001G009082X + frequencyEdge 2 = q11EdgeS001G009082F02U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 2 + (5 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (24548951519460450353021 : Int) * 5007214026496063645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G009082X + frequencyEdge 2) = N3.frac (24548951519460450353021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082F02U = N3.frac (24548951519460450353021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24548951519460450353021 : Int) * 5007214026496063645000 = (24548951519460450353021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X + frequencyEdge 2) = q11EdgeS001G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082F02LogArgument_exact : q11EdgeS001G009082F02U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082F02LogArgument := by
  have hBridge1 : q11EdgeS001G009082F02U = N3.frac (24548951519460450353021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24548951519460450353021 : Int) * (24548951519460450353021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (602651020704819554147649942905395163523826441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082F02U * q11EdgeS001G009082F02U) = N3.frac (602651020704819554147649942905395163523826441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02U ^ 2) = (q11EdgeS001G009082F02U * q11EdgeS001G009082F02U) := pow_two q11EdgeS001G009082F02U
  have hBridge8 : (q11EdgeS001G009082F02U ^ 2) = N3.frac (602651020704819554147649942905395163523826441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602651020704819554147649942905395163523826441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082F02U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082F02LogArgument = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 = (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082F02U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082F02AtanArgument_exact : q11EdgeS001G009082F02U / q11EdgeS001G009082Y = q11EdgeS001G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G009082F02U = N3.frac (24548951519460450353021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24548951519460450353021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (24548951519460450353021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082F02U / q11EdgeS001G009082Y) = N3.frac (24548951519460450353021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082F02AtanArgument = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24548951519460450353021 : Int) * 434919971650000000000 = (24548951519460450353021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082F02U / q11EdgeS001G009082Y) = q11EdgeS001G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082F02LogK : Int := 5
def q11EdgeS001G009082F02LogDown : Rat := ((413075778821 : Rat) / 549755813888)
def q11EdgeS001G009082F02LogUp : Rat := ((826151557643 : Rat) / 1099511627776)
def q11EdgeS001G009082F02LogY : Rat := ((-136680035067 : Rat) / 962831592709)
theorem q11EdgeS001G009082F02LogK_exact : logRed q11EdgeS001G009082F02LogArgument = q11EdgeS001G009082F02LogK := by
  have hBridge1 : q11EdgeS001G009082F02LogArgument = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-155369502747746187960671059230141241176839 : Int) * 602840176086559590951372442905395163523826441 + (3735731492784674401177688512555468863824369 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082F02LogArgument.num = (602840176086559590951372442905395163523826441 : Int) ∧ q11EdgeS001G009082F02LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (-155369502747746187960671059230141241176839) (3735731492784674401177688512555468863824369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602840176086559590951372442905395163523826441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602840176086559590951372442905395163523826441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602840176086559590951372442905395163523826441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401155076914222757732983178878250976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602840176086559590951372442905395163523826441 : Int) * 1 * (401155076914222757732983178878250976400000000 : Int) = (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (602840176086559590951372442905395163523826441) (401155076914222757732983178878250976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (401155076914222757732983178878250976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401155076914222757732983178878250976399999999 rfl
  have hInt41 : (4 : Int) * 401155076914222757732983178878250976400000000 < (602840176086559590951372442905395163523826441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203900220602787741922184613203181584971479322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602840176086559590951372442905395163523826441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G009082F02LogDown_exact : rdn (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK) = q11EdgeS001G009082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogArgument = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602840176086559590951372442905395163523826441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK) = N3.frac (602840176086559590951372442905395163523826441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802310153828445515465966357756501952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826151557642 : Int) * 802310153828445515465966357756501952800000000 ≤ (602840176086559590951372442905395163523826441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340713072830527260837142159665347006418825216 rfl
  have hInt18 : (602840176086559590951372442905395163523826441 : Int) * 1099511627776 < ((826151557642 : Int)+1) * 802310153828445515465966357756501952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461597080997918254628824198091154946381174783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK)) = N3.frac (826151557642) 1099511627776 := root129_rdn_cert (826151557642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F02LogDown = N3.frac (413075778821) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826151557642 : Int) * 549755813888 = (413075778821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK)) = q11EdgeS001G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F02LogUp_exact : rup (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK) = q11EdgeS001G009082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogArgument = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602840176086559590951372442905395163523826441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (602840176086559590951372442905395163523826441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK) = N3.frac (602840176086559590951372442905395163523826441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802310153828445515465966357756501952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826151557643 : Int)-1) * 802310153828445515465966357756501952800000000 < (602840176086559590951372442905395163523826441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340713072830527260837142159665347006418825215 rfl
  have hInt18 : (602840176086559590951372442905395163523826441 : Int) * 1099511627776 ≤ (826151557643 : Int) * 802310153828445515465966357756501952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461597080997918254628824198091154946381174784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK)) = N3.frac (826151557643) 1099511627776 := root129_rup_cert (826151557643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F02LogUp = N3.frac (826151557643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826151557643 : Int) * 1099511627776 = (826151557643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082F02LogArgument / pow2z q11EdgeS001G009082F02LogK)) = q11EdgeS001G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F02LogY_exact : logCoordinate q11EdgeS001G009082F02LogDown = q11EdgeS001G009082F02LogY := by
  have hBridge1 : q11EdgeS001G009082F02LogDown = N3.frac (413075778821) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413075778821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136680035067 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082F02LogDown - (1 : Rat)) = N3.frac (-136680035067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413075778821 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962831592709 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082F02LogDown + (1 : Rat)) = N3.frac (962831592709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136680035067 : Int) * 549755813888 * (962831592709 : Int) = (-136680035067 : Int) * 549755813888 * (962831592709 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082F02LogDown - (1 : Rat)) / (q11EdgeS001G009082F02LogDown + (1 : Rat))) = N3.frac (-136680035067) (962831592709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082F02LogDown = ((q11EdgeS001G009082F02LogDown - (1 : Rat)) / (q11EdgeS001G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082F02LogDown = N3.frac (-136680035067) (962831592709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt23 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136680035067 : Int) * 962831592709 = (-136680035067 : Int) * 962831592709 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082F02LogDown = q11EdgeS001G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082F02LogH0 : Rat := ((37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916 : Rat) / 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055)
def q11EdgeS001G009082F02LogH1 : Rat := ((41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447 : Rat) / 121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965)
def q11EdgeS001G009082F02LogH2 : Rat := ((8892001314850980499663348603590621332469897392531019391802487475191874976 : Rat) / 43819223936841429812116130857471629333688892721286680255086284054396438255)
def q11EdgeS001G009082F02LogH3 : Rat := ((1372020384511313841225585452532322610582018133185 : Rat) / 9453530142638216486801664699949328507366863857371)
def q11EdgeS001G009082F02LogH4 : Rat := ((10365624322977293428795892 : Rat) / 91777422915936416533909419)
def q11EdgeS001G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F02LogP1 : Rat := ((18681431985916349694489 : Rat) / 927044675918549661958681)
def q11EdgeS001G009082F02LogP2 : Rat := ((348995901044418489209983262423920083636971121 : Rat) / 859411831148928771527424063631757137033351259761)
def q11EdgeS001G009082F02LogP3 : Rat := ((6519743188724896757352724858567100385030550110617194999713665852169 : Rat) / 796713162488025996583929651954029624248888958568848731910659710079935241)
def q11EdgeS001G009082F02LogP4 : Rat := ((121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641 : Rat) / 738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121)
def q11EdgeS001G009082F02LogP5 : Rat := ((2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449 : Rat) / 684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401)
def q11EdgeS001G009082F02LogP6 : Rat := ((42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561 : Rat) / 634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081)
theorem q11EdgeS001G009082F02LogH6_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 6 0 = q11EdgeS001G009082F02LogH6 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082F02LogH5_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 5 1 = q11EdgeS001G009082F02LogH5 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927044675918549661958681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH6)) = q11EdgeS001G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 5 0 q11EdgeS001G009082F02LogH6 q11EdgeS001G009082F02LogH5 q11EdgeS001G009082F02LogH6_exact hBridge32
theorem q11EdgeS001G009082F02LogH4_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 4 2 = q11EdgeS001G009082F02LogH4 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH4 = N3.frac (10365624322977293428795892) (91777422915936416533909419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10197491435104046281545491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (1 : Int) * (10197491435104046281545491 : Int) = (18681431985916349694489 : Int) * 927044675918549661958681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH5) = N3.frac (18681431985916349694489) (10197491435104046281545491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10197491435104046281545491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91777422915936416533909419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10197491435104046281545491 + (18681431985916349694489 : Int) * 9) * (91777422915936416533909419 : Int) = (10365624322977293428795892 : Int) * 9 * 10197491435104046281545491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH5)) = N3.frac (10365624322977293428795892) (91777422915936416533909419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91777422915936416533909419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91777422915936416533909419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10365624322977293428795892 : Int) * 91777422915936416533909419 = (10365624322977293428795892 : Int) * 91777422915936416533909419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH5)) = q11EdgeS001G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 4 1 q11EdgeS001G009082F02LogH5 q11EdgeS001G009082F02LogH4 q11EdgeS001G009082F02LogH5_exact hBridge32
theorem q11EdgeS001G009082F02LogH3_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 3 3 = q11EdgeS001G009082F02LogH3 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH3 = N3.frac (1372020384511313841225585452532322610582018133185) (9453530142638216486801664699949328507366863857371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH4 = N3.frac (10365624322977293428795892) (91777422915936416533909419) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91777422915936416533909419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (10365624322977293428795892 : Int) * (9453530142638216486801664699949328507366863857371 : Int) = (21516078420140057396776209682418538101037582132 : Int) * 927044675918549661958681 * 91777422915936416533909419 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH4) = N3.frac (21516078420140057396776209682418538101037582132) (9453530142638216486801664699949328507366863857371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9453530142638216486801664699949328507366863857371 + (21516078420140057396776209682418538101037582132 : Int) * 7) * (9453530142638216486801664699949328507366863857371 : Int) = (1372020384511313841225585452532322610582018133185 : Int) * 7 * 9453530142638216486801664699949328507366863857371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH4)) = N3.frac (1372020384511313841225585452532322610582018133185) (9453530142638216486801664699949328507366863857371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1372020384511313841225585452532322610582018133185 : Int) * 9453530142638216486801664699949328507366863857371 = (1372020384511313841225585452532322610582018133185 : Int) * 9453530142638216486801664699949328507366863857371 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH4)) = q11EdgeS001G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 3 2 q11EdgeS001G009082F02LogH4 q11EdgeS001G009082F02LogH3 q11EdgeS001G009082F02LogH4_exact hBridge32
theorem q11EdgeS001G009082F02LogH2_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 2 4 = q11EdgeS001G009082F02LogH2 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH2 = N3.frac (8892001314850980499663348603590621332469897392531019391802487475191874976) (43819223936841429812116130857471629333688892721286680255086284054396438255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH3 = N3.frac (1372020384511313841225585452532322610582018133185) (9453530142638216486801664699949328507366863857371) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9453530142638216486801664699949328507366863857371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8763844787368285962423226171494325866737778544257336051017256810879287651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (1372020384511313841225585452532322610582018133185 : Int) * (8763844787368285962423226171494325866737778544257336051017256810879287651 : Int) = (25631305496538907448024486419259093146423769654736668157046132862517465 : Int) * 927044675918549661958681 * 9453530142638216486801664699949328507366863857371 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH3) = N3.frac (25631305496538907448024486419259093146423769654736668157046132862517465) (8763844787368285962423226171494325866737778544257336051017256810879287651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8763844787368285962423226171494325866737778544257336051017256810879287651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43819223936841429812116130857471629333688892721286680255086284054396438255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8763844787368285962423226171494325866737778544257336051017256810879287651 + (25631305496538907448024486419259093146423769654736668157046132862517465 : Int) * 5) * (43819223936841429812116130857471629333688892721286680255086284054396438255 : Int) = (8892001314850980499663348603590621332469897392531019391802487475191874976 : Int) * 5 * 8763844787368285962423226171494325866737778544257336051017256810879287651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH3)) = N3.frac (8892001314850980499663348603590621332469897392531019391802487475191874976) (43819223936841429812116130857471629333688892721286680255086284054396438255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43819223936841429812116130857471629333688892721286680255086284054396438255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43819223936841429812116130857471629333688892721286680255086284054396438255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8892001314850980499663348603590621332469897392531019391802487475191874976 : Int) * 43819223936841429812116130857471629333688892721286680255086284054396438255 = (8892001314850980499663348603590621332469897392531019391802487475191874976 : Int) * 43819223936841429812116130857471629333688892721286680255086284054396438255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH3)) = q11EdgeS001G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 2 3 q11EdgeS001G009082F02LogH3 q11EdgeS001G009082F02LogH2 q11EdgeS001G009082F02LogH3_exact hBridge32
theorem q11EdgeS001G009082F02LogH1_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 1 5 = q11EdgeS001G009082F02LogH1 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH1 = N3.frac (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447) (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH2 = N3.frac (8892001314850980499663348603590621332469897392531019391802487475191874976) (43819223936841429812116130857471629333688892721286680255086284054396438255) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43819223936841429812116130857471629333688892721286680255086284054396438255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (8892001314850980499663348603590621332469897392531019391802487475191874976 : Int) * (40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655 : Int) = (166115317782067345303281644614751525266677430824931562342109213651745331177689830960912684207264 : Int) * 927044675918549661958681 * 43819223936841429812116130857471629333688892721286680255086284054396438255 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH2) = N3.frac (166115317782067345303281644614751525266677430824931562342109213651745331177689830960912684207264) (40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655 + (166115317782067345303281644614751525266677430824931562342109213651745331177689830960912684207264 : Int) * 3) * (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 : Int) = (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447 : Int) * 3 * 40622378253531517161185947780691902402841594992064423448758830293226364080805969927290513377741655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH2)) = N3.frac (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447) (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447 : Int) * 121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 = (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447 : Int) * 121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH2)) = q11EdgeS001G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 1 4 q11EdgeS001G009082F02LogH2 q11EdgeS001G009082F02LogH1 q11EdgeS001G009082F02LogH2_exact hBridge32
theorem q11EdgeS001G009082F02LogH0_exact : hsum (q11EdgeS001G009082F02LogY ^ 2) 0 6 = q11EdgeS001G009082F02LogH0 := by
  have hBridge1 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt2 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge6 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge8 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F02LogH0 = N3.frac (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916) (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F02LogH1 = N3.frac (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447) (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965) := rfl
  have hInt19 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18681431985916349694489 : Int) * (41120724206877719197095792714536156978641627284539218135785157934181600074339039420173251430363447 : Int) * (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) = (256064670827470047818870895315035199149936379080854015376384747243920775339454544118855397324640061870771873972227647861 : Int) * 927044675918549661958681 * 121867134760594551483557843342075707208524784976193270346276490879679092242417909781871540133224965 := rfl
  have hBridge23 : ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH1) = N3.frac (256064670827470047818870895315035199149936379080854015376384747243920775339454544118855397324640061870771873972227647861) (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 + (256064670827470047818870895315035199149936379080854015376384747243920775339454544118855397324640061870771873972227647861 : Int) * 1) * (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) = (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916 : Int) * 1 * 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH1)) = N3.frac (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916) (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916 : Int) * 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 = (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916 : Int) * 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F02LogY ^ 2) * q11EdgeS001G009082F02LogH1)) = q11EdgeS001G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 0 5 q11EdgeS001G009082F02LogH1 q11EdgeS001G009082F02LogH0 q11EdgeS001G009082F02LogH1_exact hBridge32
theorem q11EdgeS001G009082F02LogP0_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F02LogP0 := by
  have hBridge1 : q11EdgeS001G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082F02LogP1_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F02LogP1 := by
  have hBridge1 : q11EdgeS001G009082F02LogP1 = N3.frac (18681431985916349694489) (927044675918549661958681) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18681431985916349694489 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 1 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP0 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18681431985916349694489 : Int) * 927044675918549661958681 = (18681431985916349694489 : Int) * 927044675918549661958681 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP0 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 0 q11EdgeS001G009082F02LogP0 q11EdgeS001G009082F02LogP1 q11EdgeS001G009082F02LogP0_exact hBridge19
theorem q11EdgeS001G009082F02LogP2_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F02LogP2 := by
  have hBridge1 : q11EdgeS001G009082F02LogP2 = N3.frac (348995901044418489209983262423920083636971121) (859411831148928771527424063631757137033351259761) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP1 = N3.frac (18681431985916349694489) (927044675918549661958681) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859411831148928771527424063631757137033351259761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18681431985916349694489 : Int) * (18681431985916349694489 : Int) * (859411831148928771527424063631757137033351259761 : Int) = (348995901044418489209983262423920083636971121 : Int) * 927044675918549661958681 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP1 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (348995901044418489209983262423920083636971121) (859411831148928771527424063631757137033351259761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859411831148928771527424063631757137033351259761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859411831148928771527424063631757137033351259761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348995901044418489209983262423920083636971121 : Int) * 859411831148928771527424063631757137033351259761 = (348995901044418489209983262423920083636971121 : Int) * 859411831148928771527424063631757137033351259761 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP1 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 1 q11EdgeS001G009082F02LogP1 q11EdgeS001G009082F02LogP2 q11EdgeS001G009082F02LogP1_exact hBridge19
theorem q11EdgeS001G009082F02LogP3_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F02LogP3 := by
  have hBridge1 : q11EdgeS001G009082F02LogP3 = N3.frac (6519743188724896757352724858567100385030550110617194999713665852169) (796713162488025996583929651954029624248888958568848731910659710079935241) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP2 = N3.frac (348995901044418489209983262423920083636971121) (859411831148928771527424063631757137033351259761) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (859411831148928771527424063631757137033351259761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796713162488025996583929651954029624248888958568848731910659710079935241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (348995901044418489209983262423920083636971121 : Int) * (18681431985916349694489 : Int) * (796713162488025996583929651954029624248888958568848731910659710079935241 : Int) = (6519743188724896757352724858567100385030550110617194999713665852169 : Int) * 859411831148928771527424063631757137033351259761 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP2 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (6519743188724896757352724858567100385030550110617194999713665852169) (796713162488025996583929651954029624248888958568848731910659710079935241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796713162488025996583929651954029624248888958568848731910659710079935241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796713162488025996583929651954029624248888958568848731910659710079935241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6519743188724896757352724858567100385030550110617194999713665852169 : Int) * 796713162488025996583929651954029624248888958568848731910659710079935241 = (6519743188724896757352724858567100385030550110617194999713665852169 : Int) * 796713162488025996583929651954029624248888958568848731910659710079935241 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP2 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 2 q11EdgeS001G009082F02LogP2 q11EdgeS001G009082F02LogP3 q11EdgeS001G009082F02LogP2_exact hBridge19
theorem q11EdgeS001G009082F02LogP4_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F02LogP4 := by
  have hBridge1 : q11EdgeS001G009082F02LogP4 = N3.frac (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641) (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP3 = N3.frac (6519743188724896757352724858567100385030550110617194999713665852169) (796713162488025996583929651954029624248888958568848731910659710079935241) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (796713162488025996583929651954029624248888958568848731910659710079935241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6519743188724896757352724858567100385030550110617194999713665852169 : Int) * (18681431985916349694489 : Int) * (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 : Int) = (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641 : Int) * 796713162488025996583929651954029624248888958568848731910659710079935241 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP3 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641) (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641 : Int) * 738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 = (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641 : Int) * 738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP3 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 3 q11EdgeS001G009082F02LogP3 q11EdgeS001G009082F02LogP4 q11EdgeS001G009082F02LogP3_exact hBridge19
theorem q11EdgeS001G009082F02LogP5_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F02LogP5 := by
  have hBridge1 : q11EdgeS001G009082F02LogP5 = N3.frac (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449) (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP4 = N3.frac (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641) (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121798138945805542327766775912808266590175172210758693621428614885529994371578294987996641 : Int) * (18681431985916349694489 : Int) * (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 : Int) = (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449 : Int) * 738588695518754857476108141467125498233483545310262244522887823513206619651017635041645697777121 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP4 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449) (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449 : Int) * 684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 = (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449 : Int) * 684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP4 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 4 q11EdgeS001G009082F02LogP4 q11EdgeS001G009082F02LogP5 q11EdgeS001G009082F02LogP4_exact hBridge19
theorem q11EdgeS001G009082F02LogP6_exact : (q11EdgeS001G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F02LogP6 := by
  have hBridge1 : q11EdgeS001G009082F02LogP6 = N3.frac (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561) (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081) := rfl
  have hBridge2 : q11EdgeS001G009082F02LogP5 = N3.frac (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449) (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401) := rfl
  have hBridge3 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hInt4 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge8 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge10 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge9.trans hBridge8
  have hInt11 : (684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2275363648727255527444531282397915965659451728082891304960493699135684014804150582969767300406956626902508211449 : Int) * (18681431985916349694489 : Int) * (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 : Int) = (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561 : Int) * 684704717874288449848865434956643255158093825596667585804284835639443224792756647933313669667121973835317887296649137401 * 927044675918549661958681 := rfl
  have hBridge15 : (q11EdgeS001G009082F02LogP5 * (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561) (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561 : Int) * 634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 = (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561 : Int) * 634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 := rfl
  have hBridge19 : (q11EdgeS001G009082F02LogP5 * (q11EdgeS001G009082F02LogY ^ 2)) = q11EdgeS001G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02LogY ^ 2) 5 q11EdgeS001G009082F02LogP5 q11EdgeS001G009082F02LogP6 q11EdgeS001G009082F02LogP5_exact hBridge19
def q11EdgeS001G009082F02LogPositive : QI := ⟨((1748164531167 : Rat) / 549755813888), ((3496329062379 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082F02LogPositive_exact : logPos q11EdgeS001G009082F02LogArgument q11EdgeS001G009082F02LogK = q11EdgeS001G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082F02LogArgument q11EdgeS001G009082F02LogK q11EdgeS001G009082F02LogDown q11EdgeS001G009082F02LogUp q11EdgeS001G009082F02LogY q11EdgeS001G009082F02LogH0 q11EdgeS001G009082F02LogP6 q11EdgeS001G009082F02LogPositive
    q11EdgeS001G009082F02LogDown_exact q11EdgeS001G009082F02LogUp_exact q11EdgeS001G009082F02LogY_exact q11EdgeS001G009082F02LogH0_exact q11EdgeS001G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02LogDown = N3.frac (413075778821) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082F02LogUp = N3.frac (826151557643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082F02LogY = N3.frac (-136680035067) (962831592709) := rfl
  have hBridge7 : q11EdgeS001G009082F02LogH0 = N3.frac (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916) (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055) := rfl
  have hBridge8 : q11EdgeS001G009082F02LogP6 = N3.frac (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561) (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413075778821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413075778820 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962831592709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962831592708 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136680035067 : Int) * 1 < (0 : Int) * 962831592709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136680035066 rfl
  have hBridge16 : q11EdgeS001G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082F02LogY) = N3.frac (136680035067) (962831592709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136680035067) (962831592709))
  have hInt18 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136680035067 : Int) * (37914824153913334789506469817930414232845096786897571234612050707413298138941070180451107229016348622813255675287930204916 : Int) * (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) = (-5182199494916013204308655358338106122711103732012169062483905574830031746492591310510565353940931729682412941890791065729767375789372 : Int) * 962831592709 * 37658759483085864741687598922615379033695160407816717219235665960169377363601615636332251831691708560942483801315702557055 := rfl
  have hBridge22 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0) = N3.frac (-5182199494916013204308655358338106122711103732012169062483905574830031746492591310510565353940931729682412941890791065729767375789372) (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5182199494916013204308655358338106122711103732012169062483905574830031746492591310510565353940931729682412941890791065729767375789372 : Int) * (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) = (-10364398989832026408617310716676212245422207464024338124967811149660063492985182621021130707881863459364825883781582131459534751578744 : Int) * 1 * 36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) = N3.frac (-10364398989832026408617310716676212245422207464024338124967811149660063492985182621021130707881863459364825883781582131459534751578744) (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611159147498497391870352880898407088906020864037853700959388084416334675972323965389598083324782751406136443417529104601600636673885391596881044856728161429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136680035067 : Int) * (42507051246924684736032908928582727613731776809033582362211356701392677140433065741771631473703120558375565368520879154214104962004561 : Int) * (611159147498497391870352880898407088906020864037853700959388084416334675972323965389598083324782751406136443417529104601600636673885391596881044856728161429 : Int) = (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 962831592709 * 634751863281671713991336956129446557472579539942842680571196529549849187459441911915218676971800806296278728412837004372930048782069862753728081 := rfl
  have hBridge32 : ((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) = N3.frac (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587) (611159147498497391870352880898407088906020864037853700959388084416334675972323965389598083324782751406136443417529104601600636673885391596881044856728161429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962831592709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136680035067 : Int) * (-136680035067 : Int) * (927044675918549661958681 : Int) = (18681431985916349694489 : Int) * 962831592709 * 962831592709 := rfl
  have hBridge37 : (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) = N3.frac (18681431985916349694489) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082F02LogY ^ 2) = (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogY) := pow_two q11EdgeS001G009082F02LogY
  have hBridge39 : (q11EdgeS001G009082F02LogY ^ 2) = N3.frac (18681431985916349694489) (927044675918549661958681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927044675918549661958681 - (18681431985916349694489 : Int) * 1) * (927044675918549661958681 : Int) = (908363243932633312264192 : Int) * 1 * 927044675918549661958681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2)) = N3.frac (908363243932633312264192) (927044675918549661958681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (611159147498497391870352880898407088906020864037853700959388084416334675972323965389598083324782751406136443417529104601600636673885391596881044856728161429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927044675918549661958681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (598843313814159479518359306367197798275442059068873118690479699707806010182501775651828167314139983924365752694920326039468549016175663594458917870740963328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908363243932633312264192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 927044675918549661958681 * (598843313814159479518359306367197798275442059068873118690479699707806010182501775651828167314139983924365752694920326039468549016175663594458917870740963328 : Int) = (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 611159147498497391870352880898407088906020864037853700959388084416334675972323965389598083324782751406136443417529104601600636673885391596881044856728161429 * (908363243932633312264192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))) = N3.frac (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587) (598843313814159479518359306367197798275442059068873118690479699707806010182501775651828167314139983924365752694920326039468549016175663594458917870740963328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (598843313814159479518359306367197798275442059068873118690479699707806010182501775651828167314139983924365752694920326039468549016175663594458917870740963328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * (299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 : Int) = (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 1 * 598843313814159479518359306367197798275442059068873118690479699707806010182501775651828167314139983924365752694920326039468549016175663594458917870740963328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2)))) = N3.frac (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587) (299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G009082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826151557643 : Int) * 549755813888 - (413075778821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826151557642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413075778821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826151557642 : Int) = (1 : Int) * 1099511627776 * (413075778821 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) / q11EdgeS001G009082F02LogDown) = N3.frac (1) (826151557642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10364398989832026408617310716676212245422207464024338124967811149660063492985182621021130707881863459364825883781582131459534751578744 : Int) * 299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 - (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995) * (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) = (-4707319544227506235680319719009883815385499897068618097270012684455068034070368255472049734225828699569941560713685199209141858722789076949469440809776499709 : Int) * 36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 * 299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) = N3.frac (-4707319544227506235680319719009883815385499897068618097270012684455068034070368255472049734225828699569941560713685199209141858722789076949469440809776499709) (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4707319544227506235680319719009883815385499897068618097270012684455068034070368255472049734225828699569941560713685199209141858722789076949469440809776499709 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) * (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Int) = (998822817016565945752587511636682894756767645554957566388405917140395963436469633951485691293622085555499178914586332338375253318698475996154922138786608836538839382955959 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogK : Rat) * L2.lo)) = N3.frac (998822817016565945752587511636682894756767645554957566388405917140395963436469633951485691293622085555499178914586332338375253318698475996154922138786608836538839382955959) (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10364398989832026408617310716676212245422207464024338124967811149660063492985182621021130707881863459364825883781582131459534751578744 : Int) * 299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 + (5809865255024431985628897630824704608855368484990927399647680929611996559291400709151662956531543406266100895125384540719653167032802100093940587 : Int) * 36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995) * (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) = (-4707319543588421057627632200590705075994782390094527563921010670493823131813048633949995656219145774351471786024414100745349559243627228575861209799443035139 : Int) * 36259043372544720695443617739175757834830436673043407813552541788048177362405394987695420558212210355601702068563230602740569594511995 * 299421656907079739759179653183598899137721029534436559345239849853903005091250887825914083657069991962182876347460163019734274508087831797229458935370481664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) = N3.frac (-4707319543588421057627632200590705075994782390094527563921010670493823131813048633949995656219145774351471786024414100745349559243627228575861209799443035139) (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826151557642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4707319543588421057627632200590705075994782390094527563921010670493823131813048633949995656219145774351471786024414100745349559243627228575861209799443035139 : Int) * 826151557642 + (1 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) * (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) = (-4707319543568487437727558585271103832551366666843761164533347248881330455645709077413171501164283162677041385038150825124688487224826957935113561850039448579 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 * 826151557642 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) / q11EdgeS001G009082F02LogDown)) = N3.frac (-4707319543568487437727558585271103832551366666843761164533347248881330455645709077413171501164283162677041385038150825124688487224826957935113561850039448579) (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4707319543568487437727558585271103832551366666843761164533347248881330455645709077413171501164283162677041385038150825124688487224826957935113561850039448579 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520) * (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Int) = (998822817029135731786887401952467862394171279337350957616119286866495123292209230066001025603422033886283529284635401206517451165941091959991264081563502545230209416357961 : Int) * 16468191129889385686754880925097939452574656624394010763988191741964665280018798830425274601138849557920058199110308966085385097944830748847620241445376491520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) / q11EdgeS001G009082F02LogDown)) + ((q11EdgeS001G009082F02LogK : Rat) * L2.hi)) = N3.frac (998822817029135731786887401952467862394171279337350957616119286866495123292209230066001025603422033886283529284635401206517451165941091959991264081563502545230209416357961) (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496329062334 : Int) * 314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 ≤ (998822817016565945752587511636682894756767645554957566388405917140395963436469633951485691293622085555499178914586332338375253318698475996154922138786608836538839382955959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308582279530069856080720462241176883545520427665606474397335862058246103505122553752239692138986014000715545345461198305065771166174761702841236882771195799721910609117184 rfl
  have hInt115 : (998822817016565945752587511636682894756767645554957566388405917140395963436469633951485691293622085555499178914586332338375253318698475996154922138786608836538839382955959 : Int) * 1099511627776 < ((3496329062334 : Int)+1) * 314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5523538834824737859153822981791016779771332290639153272726999231057967540157880482861523245284645597063885026973588798308425800851581620820953391379204200278089390882815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogK : Rat) * L2.lo))) = N3.frac (3496329062334) 1099511627776 := root129_rdn_cert (3496329062334 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496329062379 : Int)-1) * 314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 < (998822817029135731786887401952467862394171279337350957616119286866495123292209230066001025603422033886283529284635401206517451165941091959991264081563502545230209416357961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308552174843811892373240346623739591649424347558725086815976489099143637760343575688748873332472157897780277162484429812572776211155134629669512064335420029104620606324735 rfl
  have hInt119 : (998822817029135731786887401952467862394171279337350957616119286866495123292209230066001025603422033886283529284635401206517451165941091959991264081563502545230209416357961 : Int) * 1099511627776 ≤ (3496329062379 : Int) * 314105818364894593939874285222967900325291759956245627670062861289304071045280434235101215384270659597779430372434787103374196967026343323662190274150400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5553643521082701566633938599228308675867412397520540854086372190160433284936858546352342051798501699999153209950357290801420755871208693992678209814979970895379393675264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) / q11EdgeS001G009082F02LogDown)) + ((q11EdgeS001G009082F02LogK : Rat) * L2.hi))) = N3.frac (3496329062379) 1099511627776 := root129_rup_cert (3496329062379 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082F02LogPositive.lo = N3.frac (1748164531167) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G009082F02LogPositive.hi = N3.frac (3496329062379) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496329062334 : Int) * 549755813888 = (1748164531167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogK : Rat) * L2.lo))) = q11EdgeS001G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496329062379 : Int) * 1099511627776 = (3496329062379 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082F02LogY * q11EdgeS001G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F02LogY) * q11EdgeS001G009082F02LogP6) / ((1 : Rat) - (q11EdgeS001G009082F02LogY ^ 2))))) + ((q11EdgeS001G009082F02LogUp - q11EdgeS001G009082F02LogDown) / q11EdgeS001G009082F02LogDown)) + ((q11EdgeS001G009082F02LogK : Rat) * L2.hi))) = q11EdgeS001G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082F02LogValue : QI := ⟨((1748164531167 : Rat) / 549755813888), ((3496329062379 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082F02LogValue_exact : logI q11EdgeS001G009082F02LogArgument = q11EdgeS001G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082F02LogArgument q11EdgeS001G009082F02LogK q11EdgeS001G009082F02LogPositive q11EdgeS001G009082F02LogValue q11EdgeS001G009082F02LogK_exact q11EdgeS001G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02LogArgument = N3.frac (602840176086559590951372442905395163523826441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (602840176086559590951372442905395163523826441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602840176086559590951372442905395163523826440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F02LogPositive.lo = N3.frac (1748164531167) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082F02LogPositive.hi = N3.frac (3496329062379) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082F02LogValue.lo = N3.frac (1748164531167) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082F02LogValue.hi = N3.frac (3496329062379) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748164531167 : Int) * 549755813888 = (1748164531167 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082F02LogPositive.lo = q11EdgeS001G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496329062379 : Int) * 1099511627776 = (3496329062379 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082F02LogPositive.hi = q11EdgeS001G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082F02AtanMagnitude : Rat := ((24548951519460450353021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082F02AtanReduced : Rat := ((434919971650000000000 : Rat) / 24548951519460450353021)
def q11EdgeS001G009082F02AtanRatio : Rat := ((434919971650000000000 : Rat) / 24548951519460450353021)
def q11EdgeS001G009082F02AtanDown : Rat := ((19479429319 : Rat) / 1099511627776)
def q11EdgeS001G009082F02AtanUp : Rat := ((2434928665 : Rat) / 137438953472)
def q11EdgeS001G009082F02AtanIndex : Nat := 0
theorem q11EdgeS001G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082F02AtanArgument = q11EdgeS001G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082F02AtanArgument = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (24548951519460450353021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24548951519460450353021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082F02AtanMagnitude = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24548951519460450353021 : Int) * 434919971650000000000 = (24548951519460450353021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082F02AtanArgument = q11EdgeS001G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082F02AtanMagnitude = q11EdgeS001G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G009082F02AtanMagnitude = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (24548951519460450353021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24114031547810450353020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (24548951519460450353021 : Int) = (434919971650000000000 : Int) * 1 * (24548951519460450353021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082F02AtanMagnitude) = N3.frac (434919971650000000000) (24548951519460450353021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082F02AtanReduced = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hInt14 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 24548951519460450353021 = (434919971650000000000 : Int) * 24548951519460450353021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082F02AtanMagnitude) = q11EdgeS001G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082F02AtanIndex_exact : atIdx q11EdgeS001G009082F02AtanReduced = q11EdgeS001G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G009082F02AtanReduced = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24548951519460450353021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24548951519460450353020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 24548951519460450353021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21069591746260450353020 rfl
  have hBridge13 : q11EdgeS001G009082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082F02AtanIndex]
theorem q11EdgeS001G009082F02AtanRatio_exact : (q11EdgeS001G009082F02AtanReduced - (q11EdgeS001G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082F02AtanReduced * ((q11EdgeS001G009082F02AtanIndex : Rat) / 4)) = q11EdgeS001G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G009082F02AtanReduced = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 24548951519460450353021) * (24548951519460450353021 : Int) = (434919971650000000000 : Int) * 24548951519460450353021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082F02AtanReduced - ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (24548951519460450353021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24548951519460450353021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082F02AtanReduced * ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082F02AtanReduced * ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (24548951519460450353021 : Int) = (434919971650000000000 : Int) * 24548951519460450353021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F02AtanReduced - ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F02AtanReduced * ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (24548951519460450353021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082F02AtanRatio = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hInt35 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24548951519460450353021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 24548951519460450353021 = (434919971650000000000 : Int) * 24548951519460450353021 := rfl
  have hBridge38 : ((q11EdgeS001G009082F02AtanReduced - ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F02AtanReduced * ((q11EdgeS001G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082F02AtanDown_exact : rdn q11EdgeS001G009082F02AtanRatio = q11EdgeS001G009082F02AtanDown := by
  have hBridge1 : q11EdgeS001G009082F02AtanRatio = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hInt2 : 0 < (24548951519460450353021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19479429319 : Int) * 24548951519460450353021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2295776882818832377301 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((19479429319 : Int)+1) * 24548951519460450353021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22253174636641617975719 rfl
  have hBridge5 : (rdn q11EdgeS001G009082F02AtanRatio) = N3.frac (19479429319) 1099511627776 := root129_rdn_cert (19479429319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19479429319 : Int) * 1099511627776 = (19479429319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082F02AtanRatio) = q11EdgeS001G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082F02AtanUp_exact : rup q11EdgeS001G009082F02AtanRatio = q11EdgeS001G009082F02AtanUp := by
  have hBridge1 : q11EdgeS001G009082F02AtanRatio = N3.frac (434919971650000000000) (24548951519460450353021) := rfl
  have hInt2 : 0 < (24548951519460450353021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19479429320 : Int)-1) * 24548951519460450353021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295776882818832377300 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (19479429320 : Int) * 24548951519460450353021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22253174636641617975720 rfl
  have hBridge5 : (rup q11EdgeS001G009082F02AtanRatio) = N3.frac (19479429320) 1099511627776 := root129_rup_cert (19479429320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F02AtanUp = N3.frac (2434928665) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19479429320 : Int) * 137438953472 = (2434928665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082F02AtanRatio) = q11EdgeS001G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082F02AtanH0 : Rat := ((1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G009082F02AtanH1 : Rat := ((352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G009082F02AtanH2 : Rat := ((174878653378625403483137160468186437126255250336302691134350871066005597699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G009082F02AtanH3 : Rat := ((144653349365750127105316818036551167134565439646175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082F02AtanH4 : Rat := ((13294768982261575670534087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F02AtanP1 : Rat := ((379448166593916803761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082F02AtanP2 : Rat := ((143980911131484840240123874441682183745121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082F02AtanP3 : Rat := ((54633292753363590027726066099150665832072735860166972998200081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082F02AtanP4 : Rat := ((20730502770252535178213251602896932856132644368502421201679717675366829313491304641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082F02AtanP5 : Rat := ((7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082F02AtanP6 : Rat := ((2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082F02AtanH6_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 6 0 = q11EdgeS001G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082F02AtanH5_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 5 1 = q11EdgeS001G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-379448166593916803761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH6)) = q11EdgeS001G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 5 0 q11EdgeS001G009082F02AtanH6 q11EdgeS001G009082F02AtanH5 q11EdgeS001G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_343dc86da98e96e8 : q11EdgeS001G009082F02AtanH4 = N3.frac (13294768982261575670534087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanH4_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 4 2 = q11EdgeS001G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH4 = N3.frac (13294768982261575670534087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_343dc86da98e96e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-379448166593916803761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-379448166593916803761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH5) = N3.frac (-379448166593916803761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-379448166593916803761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294768982261575670534087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH5)) = N3.frac (13294768982261575670534087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294768982261575670534087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294768982261575670534087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH5)) = q11EdgeS001G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 4 1 q11EdgeS001G009082F02AtanH5 q11EdgeS001G009082F02AtanH4 q11EdgeS001G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5205ba8dc2f8b21 : q11EdgeS001G009082F02AtanH3 = N3.frac (144653349365750127105316818036551167134565439646175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanH3_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 3 3 = q11EdgeS001G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH3 = N3.frac (144653349365750127105316818036551167134565439646175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5205ba8dc2f8b21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH4 = N3.frac (13294768982261575670534087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_343dc86da98e96e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-379448166593916803761 : Int) * (13294768982261575670534087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5044675715608828121140057480121687338840301207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH4) = N3.frac (-5044675715608828121140057480121687338840301207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5044675715608828121140057480121687338840301207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144653349365750127105316818036551167134565439646175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH4)) = N3.frac (144653349365750127105316818036551167134565439646175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144653349365750127105316818036551167134565439646175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144653349365750127105316818036551167134565439646175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH4)) = q11EdgeS001G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 3 2 q11EdgeS001G009082F02AtanH4 q11EdgeS001G009082F02AtanH3 q11EdgeS001G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d6059b8fa4d25057 : q11EdgeS001G009082F02AtanH2 = N3.frac (174878653378625403483137160468186437126255250336302691134350871066005597699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanH2_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 2 4 = q11EdgeS001G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH2 = N3.frac (174878653378625403483137160468186437126255250336302691134350871066005597699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6059b8fa4d25057
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH3 = N3.frac (144653349365750127105316818036551167134565439646175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5205ba8dc2f8b21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-379448166593916803761 : Int) * (144653349365750127105316818036551167134565439646175 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-7841206886929029121858421072499188133131090876717143937628572392752025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH3) = N3.frac (-7841206886929029121858421072499188133131090876717143937628572392752025) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-7841206886929029121858421072499188133131090876717143937628572392752025 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174878653378625403483137160468186437126255250336302691134350871066005597699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH3)) = N3.frac (174878653378625403483137160468186437126255250336302691134350871066005597699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174878653378625403483137160468186437126255250336302691134350871066005597699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174878653378625403483137160468186437126255250336302691134350871066005597699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH3)) = q11EdgeS001G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 2 3 q11EdgeS001G009082F02AtanH3 q11EdgeS001G009082F02AtanH2 q11EdgeS001G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_018dd65fc766da84 : q11EdgeS001G009082F02AtanH1 = N3.frac (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanH1_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 1 5 = q11EdgeS001G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH1 = N3.frac (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_018dd65fc766da84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH2 = N3.frac (174878653378625403483137160468186437126255250336302691134350871066005597699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6059b8fa4d25057
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-379448166593916803761 : Int) * (174878653378625403483137160468186437126255250336302691134350871066005597699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-66357384400932483813347410858524863720062516250256843666575712291234749769647629480724496145939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH2) = N3.frac (-66357384400932483813347410858524863720062516250256843666575712291234749769647629480724496145939) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-66357384400932483813347410858524863720062516250256843666575712291234749769647629480724496145939 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH2)) = N3.frac (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH2)) = q11EdgeS001G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 1 4 q11EdgeS001G009082F02AtanH2 q11EdgeS001G009082F02AtanH1 q11EdgeS001G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5eb2efc2ff0af1df : q11EdgeS001G009082F02AtanH0 = N3.frac (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanH0_exact : hsum (-q11EdgeS001G009082F02AtanDown ^ 2) 0 6 = q11EdgeS001G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge8 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (-379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F02AtanH0 = N3.frac (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5eb2efc2ff0af1df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F02AtanH1 = N3.frac (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_018dd65fc766da84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-379448166593916803761 : Int) * (352371503542549231111365234107117574045726183672597450197595289578375020004036043124308019848389101 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-133706720979162165830366407845756552700014772810616191602771372342907486875362514346417112202793421982052968670588208861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH1) = N3.frac (-133706720979162165830366407845756552700014772810616191602771372342907486875362514346417112202793421982052968670588208861) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-133706720979162165830366407845756552700014772810616191602771372342907486875362514346417112202793421982052968670588208861 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH1)) = N3.frac (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F02AtanDown ^ 2)) * q11EdgeS001G009082F02AtanH1)) = q11EdgeS001G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F02AtanDown ^ 2) 0 5 q11EdgeS001G009082F02AtanH1 q11EdgeS001G009082F02AtanH0 q11EdgeS001G009082F02AtanH1_exact hBridge33
theorem q11EdgeS001G009082F02AtanP0_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41f6c314b7c92460 : q11EdgeS001G009082F02AtanP1 = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP1_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP1 = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41f6c314b7c92460
  have hBridge2 : q11EdgeS001G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP0 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379448166593916803761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (379448166593916803761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP0 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 0 q11EdgeS001G009082F02AtanP0 q11EdgeS001G009082F02AtanP1 q11EdgeS001G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2d7bcffcb1d2f67 : q11EdgeS001G009082F02AtanP2 = N3.frac (143980911131484840240123874441682183745121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP2_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP2 = N3.frac (143980911131484840240123874441682183745121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2d7bcffcb1d2f67
  have hBridge2 : q11EdgeS001G009082F02AtanP1 = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41f6c314b7c92460
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379448166593916803761 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (143980911131484840240123874441682183745121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP1 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (143980911131484840240123874441682183745121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143980911131484840240123874441682183745121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (143980911131484840240123874441682183745121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP1 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 1 q11EdgeS001G009082F02AtanP1 q11EdgeS001G009082F02AtanP2 q11EdgeS001G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8390b8676e784ea5 : q11EdgeS001G009082F02AtanP3 = N3.frac (54633292753363590027726066099150665832072735860166972998200081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP3_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP3 = N3.frac (54633292753363590027726066099150665832072735860166972998200081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8390b8676e784ea5
  have hBridge2 : q11EdgeS001G009082F02AtanP2 = N3.frac (143980911131484840240123874441682183745121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2d7bcffcb1d2f67
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143980911131484840240123874441682183745121 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54633292753363590027726066099150665832072735860166972998200081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP2 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (54633292753363590027726066099150665832072735860166972998200081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54633292753363590027726066099150665832072735860166972998200081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54633292753363590027726066099150665832072735860166972998200081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP2 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 2 q11EdgeS001G009082F02AtanP2 q11EdgeS001G009082F02AtanP3 q11EdgeS001G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98659f2e5765e5ce : q11EdgeS001G009082F02AtanP4 = N3.frac (20730502770252535178213251602896932856132644368502421201679717675366829313491304641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP4_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP4 = N3.frac (20730502770252535178213251602896932856132644368502421201679717675366829313491304641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98659f2e5765e5ce
  have hBridge2 : q11EdgeS001G009082F02AtanP3 = N3.frac (54633292753363590027726066099150665832072735860166972998200081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8390b8676e784ea5
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54633292753363590027726066099150665832072735860166972998200081 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20730502770252535178213251602896932856132644368502421201679717675366829313491304641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP3 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (20730502770252535178213251602896932856132644368502421201679717675366829313491304641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20730502770252535178213251602896932856132644368502421201679717675366829313491304641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20730502770252535178213251602896932856132644368502421201679717675366829313491304641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP3 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 3 q11EdgeS001G009082F02AtanP3 q11EdgeS001G009082F02AtanP4 q11EdgeS001G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e99cf3fd9c9f416f : q11EdgeS001G009082F02AtanP5 = N3.frac (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP5_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP5 = N3.frac (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e99cf3fd9c9f416f
  have hBridge2 : q11EdgeS001G009082F02AtanP4 = N3.frac (20730502770252535178213251602896932856132644368502421201679717675366829313491304641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98659f2e5765e5ce
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20730502770252535178213251602896932856132644368502421201679717675366829313491304641 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP4 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP4 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 4 q11EdgeS001G009082F02AtanP4 q11EdgeS001G009082F02AtanP5 q11EdgeS001G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37165bf814091a9b : q11EdgeS001G009082F02AtanP6 = N3.frac (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanP6_exact : (q11EdgeS001G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G009082F02AtanP6 = N3.frac (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37165bf814091a9b
  have hBridge2 : q11EdgeS001G009082F02AtanP5 = N3.frac (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e99cf3fd9c9f416f
  have hBridge3 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19479429319 : Int) * (19479429319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379448166593916803761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F02AtanDown ^ 2) = (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanDown) := pow_two q11EdgeS001G009082F02AtanDown
  have hBridge10 : (q11EdgeS001G009082F02AtanDown ^ 2) = N3.frac (379448166593916803761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7866151268742437775890443281467430374132130128582996882330739253607105446414038872044335934248665554801 : Int) * (379448166593916803761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F02AtanP5 * (q11EdgeS001G009082F02AtanDown ^ 2)) = N3.frac (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F02AtanP5 * (q11EdgeS001G009082F02AtanDown ^ 2)) = q11EdgeS001G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F02AtanDown ^ 2) 5 q11EdgeS001G009082F02AtanP5 q11EdgeS001G009082F02AtanP6 q11EdgeS001G009082F02AtanP5_exact hBridge19
def q11EdgeS001G009082F02AtanSeries : QI := ⟨((391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Rat) / (6435 * 2 ^ 520)), ((391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G009082F02AtanShifted : QI := ⟨((391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Rat) / (6435 * 2 ^ 520)), ((391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G009082F02AtanPositive : QI := ⟨((654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Rat) / (122737884521484375 * 2 ^ 520)), ((654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G009082F02AtanValue : QI := ⟨((1707631434491 : Rat) / 1099511627776), ((1707631434493 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81958943eac7d90b : q11EdgeS001G009082F02AtanSeries.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e91048ced9e15142 : q11EdgeS001G009082F02AtanSeries.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanSeries_exact : atser q11EdgeS001G009082F02AtanRatio = q11EdgeS001G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082F02AtanRatio q11EdgeS001G009082F02AtanDown q11EdgeS001G009082F02AtanUp q11EdgeS001G009082F02AtanH0 q11EdgeS001G009082F02AtanP6 q11EdgeS001G009082F02AtanSeries
    q11EdgeS001G009082F02AtanDown_exact q11EdgeS001G009082F02AtanUp_exact q11EdgeS001G009082F02AtanH0_exact q11EdgeS001G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02AtanDown = N3.frac (19479429319) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F02AtanUp = N3.frac (2434928665) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G009082F02AtanH0 = N3.frac (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5eb2efc2ff0af1df
  have hBridge7 : q11EdgeS001G009082F02AtanP6 = N3.frac (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37165bf814091a9b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19479429319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19479429319 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (19479429319 : Int) * (1278079982932040589713849623733645121240504352677655022659573610115277665411461028827328032761465433138790017157839421012259 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (24896268691553411047770012180914285021433590137896229404562507536918214725441886163564957869804282291688780456408930268360182623021621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) = N3.frac (24896268691553411047770012180914285021433590137896229404562507536918214725441886163564957869804282291688780456408930268360182623021621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19479429319 : Int) * (2984796677074730559862791309876115943631723352590525486046660271569925519793049183463052966861934386669337244252865708406561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) = N3.frac (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat)) = N3.frac (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((24896268691553411047770012180914285021433590137896229404562507536918214725441886163564957869804282291688780456408930268360182623021621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) - ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat))) = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((24896268691553411047770012180914285021433590137896229404562507536918214725441886163564957869804282291688780456408930268360182623021621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (58142135902663281621816541658779227170223143212948856754514039496051709328903037076759203915940300116740970673997936530104469115361959 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (391270646432669105860210767883242058247110442800603019867315916181980296784893437103422122313694001018740013607333411787116233699782439042770072815969717176553 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) + ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat))) = N3.frac (391270646432669105860210767883242058247110442800603019867315916181980296784893437103422122313694001018740013607333411787116233699782439042770072815969717176553) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2434928665 : Int) * 1099511627776 - (19479429319 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082F02AtanUp - q11EdgeS001G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((391270646432669105860210767883242058247110442800603019867315916181980296784893437103422122313694001018740013607333411787116233699782439042770072815969717176553 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) + ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F02AtanUp - q11EdgeS001G009082F02AtanDown)) = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082F02AtanSeries.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81958943eac7d90b
  have hBridge52 : q11EdgeS001G009082F02AtanSeries.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e91048ced9e15142
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) - ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat))) = q11EdgeS001G009082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanH0) + ((q11EdgeS001G009082F02AtanDown * q11EdgeS001G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F02AtanUp - q11EdgeS001G009082F02AtanDown)) = q11EdgeS001G009082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69fb0dc8ff30d4be : q11EdgeS001G009082F02AtanShifted.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72775efdb65eb609 : q11EdgeS001G009082F02AtanShifted.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanShifted_exact : atanS q11EdgeS001G009082F02AtanReduced = q11EdgeS001G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082F02AtanReduced q11EdgeS001G009082F02AtanRatio q11EdgeS001G009082F02AtanIndex q11EdgeS001G009082F02AtanSeries q11EdgeS001G009082F02AtanShifted
    q11EdgeS001G009082F02AtanIndex_exact q11EdgeS001G009082F02AtanRatio_exact q11EdgeS001G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02AtanSeries.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81958943eac7d90b
  have hBridge5 : q11EdgeS001G009082F02AtanSeries.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e91048ced9e15142
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082F02AtanSeries.lo) = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082F02AtanSeries.hi) = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082F02AtanShifted.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69fb0dc8ff30d4be
  have hBridge17 : q11EdgeS001G009082F02AtanShifted.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72775efdb65eb609
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082F02AtanSeries.lo) = q11EdgeS001G009082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082F02AtanSeries.hi) = q11EdgeS001G009082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bc4027cc94c98ecd : q11EdgeS001G009082F02AtanPositive.lo = N3.frac (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beafd0df7b02df51 : q11EdgeS001G009082F02AtanPositive.hi = N3.frac (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F02AtanPositive_exact : atanP q11EdgeS001G009082F02AtanMagnitude = q11EdgeS001G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082F02AtanMagnitude q11EdgeS001G009082F02AtanReduced q11EdgeS001G009082F02AtanShifted q11EdgeS001G009082F02AtanPositive
    q11EdgeS001G009082F02AtanReduced_exact q11EdgeS001G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02AtanMagnitude = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (24548951519460450353021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24114031547810450353020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082F02AtanShifted.lo = N3.frac (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69fb0dc8ff30d4be
  have hBridge24 : q11EdgeS001G009082F02AtanShifted.hi = N3.frac (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72775efdb65eb609
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (391270646452757557781494177892182636420829467978095248915365005537758971820082704242727314079168170791953584441746898088882485318114646766266292931915694459113 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F02AtanShifted.hi) = N3.frac (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (391270646432669105860153207168698421598304844424360828432417395270199477416706468204321031121458387012034021995456630890000660138815181085605269391545508837143 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F02AtanShifted.lo) = N3.frac (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082F02AtanPositive.lo = N3.frac (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4027cc94c98ecd
  have hBridge46 : q11EdgeS001G009082F02AtanPositive.hi = N3.frac (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beafd0df7b02df51
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F02AtanShifted.hi) = q11EdgeS001G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F02AtanShifted.lo) = q11EdgeS001G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082F02AtanValue_exact : atanI q11EdgeS001G009082F02AtanArgument = q11EdgeS001G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082F02AtanArgument q11EdgeS001G009082F02AtanMagnitude q11EdgeS001G009082F02AtanPositive q11EdgeS001G009082F02AtanValue
    q11EdgeS001G009082F02AtanMagnitude_exact q11EdgeS001G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02AtanArgument = N3.frac (24548951519460450353021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (24548951519460450353021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24548951519460450353021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F02AtanPositive.lo = N3.frac (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4027cc94c98ecd
  have hBridge10 : q11EdgeS001G009082F02AtanPositive.hi = N3.frac (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beafd0df7b02df51
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1707631434491 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 419179498747236278976850831612220186533689834318757315577275127010450747131595339280181057209862781950314326383337731661448362652498460109531005169853850468587535535676850176 rfl
  have hInt13 : (654290618344586610477891366887993409480467014713745584436770404736563408028529571182136875434873835970146346239043698383388049809788943397990985318699078084368562512889718651 : Int) * 1099511627776 < ((1707631434491 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2105872488997179693846682369491824356591997006985122829224472063521672465686275933295803672481083075004789863879249477437898264956989976432376330898840731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G009082F02AtanPositive.lo) = N3.frac (1707631434491) 1099511627776 := root129_rdn_cert (1707631434491 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1707631434493 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 419179501064484236083954496336244992749763937785680421350931498727040097919045841769656036704019764364903487763594209700880989055766893786280244323859037283696921888300204031 rfl
  have hInt17 : (654290618344969767293072687137185368835102176164302460311590535097331057110274903269425802683268221794701576201686967299557771023869943039110622302996174854260392665022388357 : Int) * 1099511627776 ≤ (1707631434493 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2105870171749222586743017645467018140517893540062017055568100346932321678235773443820824178324100660415628483622771438005271861688556299683137176893653916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G009082F02AtanPositive.hi) = N3.frac (1707631434493) 1099511627776 := root129_rup_cert (1707631434493 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082F02AtanValue.lo = N3.frac (1707631434491) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082F02AtanValue.hi = N3.frac (1707631434493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707631434491 : Int) * 1099511627776 = (1707631434491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082F02AtanPositive.lo) = q11EdgeS001G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707631434493 : Int) * 1099511627776 = (1707631434493 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082F02AtanPositive.hi) = q11EdgeS001G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082F02 : EV := ⟨⟨((3328483984345 : Rat) / 1099511627776), ((416060498057 : Rat) / 137438953472)⟩, ⟨((1748164531167 : Rat) / 1099511627776), ((3496329062379 : Rat) / 2199023255552)⟩, ⟨((1707631434491 : Rat) / 1099511627776), ((1707631434493 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082F02AtU_exact : edge q11EdgeS001G009082F02U q11EdgeS001G009082Y = q11EdgeS001G009082F02 := by
  refine q11Edge082_exact q11EdgeS001G009082F02U q11EdgeS001G009082Y q11EdgeS001G009082F02LogArgument q11EdgeS001G009082F02AtanArgument q11EdgeS001G009082F02LogValue q11EdgeS001G009082F02AtanValue q11EdgeS001G009082F02
    q11EdgeS001G009082F02LogArgument_exact q11EdgeS001G009082F02AtanArgument_exact q11EdgeS001G009082F02LogValue_exact q11EdgeS001G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F02U = N3.frac (24548951519460450353021) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (24548951519460450353021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24548951519460450353021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082F02LogValue.lo = N3.frac (1748164531167) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082F02LogValue.hi = N3.frac (3496329062379) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748164531167 : Int) * (1099511627776 : Int) = (1748164531167 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) = N3.frac (1748164531167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496329062379 : Int) * (2199023255552 : Int) = (3496329062379 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) = N3.frac (3496329062379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082F02AtanValue.lo = N3.frac (1707631434491) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082F02AtanValue.hi = N3.frac (1707631434493) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748164531167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648652903391 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (648652903391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24548951519460450353021 : Int) * (648652903391 : Int) * (5505490044895506131970445803520000 : Int) = (15923748678302922159283482557994211 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (15923748678302922159283482557994211) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1707631434491 : Int) * (8602328195149228331203821568 : Int) = (1160442211058553987781484375 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.lo) = N3.frac (1160442211058553987781484375) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15923748678302922159283482557994211 : Int) * 8602328195149228331203821568 + (1160442211058553987781484375 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (16666431693380396711463632557994211 : Int) * 5505490044895506131970445803520000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.lo)) = N3.frac (16666431693380396711463632557994211) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496329062379 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297305806827 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297305806827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24548951519460450353021 : Int) * (1297305806827 : Int) * (11010980089791012263940891607040000 : Int) = (31847497357710547136942685381874367 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (31847497357710547136942685381874367) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1707631434493 : Int) * (8602328195149228331203821568 : Int) = (1160442211059913112692890625 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.hi) = N3.frac (1160442211059913112692890625) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31847497357710547136942685381874367 : Int) * 8602328195149228331203821568 + (1160442211059913112692890625 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (33332863387867235921189585381874367 : Int) * 11010980089791012263940891607040000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.hi)) = N3.frac (33332863387867235921189585381874367) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3328483984345 : Int) * 5505490044895506131970445803520000 ≤ (16666431693380396711463632557994211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668932863647199380031032300404736 rfl
  have hInt80 : (16666431693380396711463632557994211 : Int) * 1099511627776 < ((3328483984345 : Int)+1) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4836557181248306751939413503115263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.lo))) = N3.frac (3328483984345) 1099511627776 := root129_rdn_cert (3328483984345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3328483984456 : Int)-1) * 11010980089791012263940891607040000 < (33332863387867235921189585381874367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6676448155230856717452497536417791 rfl
  have hInt84 : (33332863387867235921189585381874367 : Int) * 1099511627776 ≤ (3328483984456 : Int) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4334531934560155546488394070622208 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.hi))) = N3.frac (3328483984456) 1099511627776 := root129_rup_cert (3328483984456 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082F02.g.lo = N3.frac (3328483984345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3328483984345 : Int) * 1099511627776 = (3328483984345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.lo))) = q11EdgeS001G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082F02.g.hi = N3.frac (416060498057) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3328483984456 : Int) * 137438953472 = (416060498057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F02AtanValue.hi))) = q11EdgeS001G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082F02.l.lo = N3.frac (1748164531167) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748164531167 : Int) * 1099511627776 = (1748164531167 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.lo) = q11EdgeS001G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082F02.l.hi = N3.frac (3496329062379) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496329062379 : Int) * 2199023255552 = (3496329062379 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F02LogValue.hi) = q11EdgeS001G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082F02.a.lo = N3.frac (1707631434491) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707631434491 : Int) * 1099511627776 = (1707631434491 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082F02AtanValue.lo = q11EdgeS001G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082F02.a.hi = N3.frac (1707631434493) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707631434493 : Int) * 1099511627776 = (1707631434493 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082F02AtanValue.hi = q11EdgeS001G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082F02_exact : edge (q11EdgeS001G009082X + frequencyEdge 2) q11EdgeS001G009082Y = q11EdgeS001G009082F02 := by
  rw [q11EdgeS001G009082F02U_exact]
  exact q11EdgeS001G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
