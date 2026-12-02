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
def q11EdgeS001G009082F04U : Rat := ((34563379572452577643021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082F04LogArgument : Rat := ((1194816362851172165710999206056986443710006441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082F04AtanArgument : Rat := ((34563379572452577643021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082F04U_exact : q11EdgeS001G009082X + frequencyEdge 4 = q11EdgeS001G009082F04U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 2 + (9 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (34563379572452577643021 : Int) * 5007214026496063645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G009082X + frequencyEdge 4) = N3.frac (34563379572452577643021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082F04U = N3.frac (34563379572452577643021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34563379572452577643021 : Int) * 5007214026496063645000 = (34563379572452577643021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X + frequencyEdge 4) = q11EdgeS001G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082F04LogArgument_exact : q11EdgeS001G009082F04U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082F04LogArgument := by
  have hBridge1 : q11EdgeS001G009082F04U = N3.frac (34563379572452577643021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34563379572452577643021 : Int) * (34563379572452577643021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (1194627207469432128907276706056986443710006441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082F04U * q11EdgeS001G009082F04U) = N3.frac (1194627207469432128907276706056986443710006441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04U ^ 2) = (q11EdgeS001G009082F04U * q11EdgeS001G009082F04U) := pow_two q11EdgeS001G009082F04U
  have hBridge8 : (q11EdgeS001G009082F04U ^ 2) = N3.frac (1194627207469432128907276706056986443710006441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1194627207469432128907276706056986443710006441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082F04U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082F04LogArgument = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 = (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082F04U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082F04AtanArgument_exact : q11EdgeS001G009082F04U / q11EdgeS001G009082Y = q11EdgeS001G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G009082F04U = N3.frac (34563379572452577643021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34563379572452577643021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (34563379572452577643021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082F04U / q11EdgeS001G009082Y) = N3.frac (34563379572452577643021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082F04AtanArgument = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34563379572452577643021 : Int) * 434919971650000000000 = (34563379572452577643021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082F04U / q11EdgeS001G009082Y) = q11EdgeS001G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082F04LogK : Int := 6
def q11EdgeS001G009082F04LogDown : Rat := ((818707377529 : Rat) / 1099511627776)
def q11EdgeS001G009082F04LogUp : Rat := ((409353688765 : Rat) / 549755813888)
def q11EdgeS001G009082F04LogY : Rat := ((-280804250247 : Rat) / 1918219005305)
theorem q11EdgeS001G009082F04LogK_exact : logRed q11EdgeS001G009082F04LogArgument = q11EdgeS001G009082F04LogK := by
  have hBridge1 : q11EdgeS001G009082F04LogArgument = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11797834574396663386649345422739473582043161 : Int) * 1194816362851172165710999206056986443710006441 + (-562226295292364131559050372468800091258771570 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082F04LogArgument.num = (1194816362851172165710999206056986443710006441 : Int) ∧ q11EdgeS001G009082F04LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (11797834574396663386649345422739473582043161) (-562226295292364131559050372468800091258771570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1194816362851172165710999206056986443710006441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1194816362851172165710999206056986443710006441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1194816362851172165710999206056986443710006441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194816362851172165710999206056986443710006441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (1194816362851172165710999206056986443710006441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802310153828445515465966357756501952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802310153828445515465966357756501952799999999 rfl
  have hInt41 : (4 : Int) * 802310153828445515465966357756501952800000000 < (1194816362851172165710999206056986443710006441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375208473239734435269132187144951519930019322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1194816362851172165710999206056986443710006441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G009082F04LogDown_exact : rdn (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK) = q11EdgeS001G009082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogArgument = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604620307656891030931932715513003905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194816362851172165710999206056986443710006441 : Int) * 1 * (1604620307656891030931932715513003905600000000 : Int) = (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK) = N3.frac (1194816362851172165710999206056986443710006441) (1604620307656891030931932715513003905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604620307656891030931932715513003905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818707377529 : Int) * 1604620307656891030931932715513003905600000000 ≤ (1194816362851172165710999206056986443710006441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341749690920095018029759889843901180954505216 rfl
  have hInt18 : (1194816362851172165710999206056986443710006441 : Int) * 1099511627776 < ((818707377529 : Int)+1) * 1604620307656891030931932715513003905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262870616736796012902172825669102724645494783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK)) = N3.frac (818707377529) 1099511627776 := root129_rdn_cert (818707377529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F04LogDown = N3.frac (818707377529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818707377529 : Int) * 1099511627776 = (818707377529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK)) = q11EdgeS001G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F04LogUp_exact : rup (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK) = q11EdgeS001G009082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogArgument = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604620307656891030931932715513003905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194816362851172165710999206056986443710006441 : Int) * 1 * (1604620307656891030931932715513003905600000000 : Int) = (1194816362851172165710999206056986443710006441 : Int) * 25072192307138922358311448679890686025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK) = N3.frac (1194816362851172165710999206056986443710006441) (1604620307656891030931932715513003905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604620307656891030931932715513003905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818707377530 : Int)-1) * 1604620307656891030931932715513003905600000000 < (1194816362851172165710999206056986443710006441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341749690920095018029759889843901180954505215 rfl
  have hInt18 : (1194816362851172165710999206056986443710006441 : Int) * 1099511627776 ≤ (818707377530 : Int) * 1604620307656891030931932715513003905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1262870616736796012902172825669102724645494784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK)) = N3.frac (818707377530) 1099511627776 := root129_rup_cert (818707377530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F04LogUp = N3.frac (409353688765) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818707377530 : Int) * 549755813888 = (409353688765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082F04LogArgument / pow2z q11EdgeS001G009082F04LogK)) = q11EdgeS001G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F04LogY_exact : logCoordinate q11EdgeS001G009082F04LogDown = q11EdgeS001G009082F04LogY := by
  have hBridge1 : q11EdgeS001G009082F04LogDown = N3.frac (818707377529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818707377529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280804250247 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082F04LogDown - (1 : Rat)) = N3.frac (-280804250247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818707377529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918219005305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082F04LogDown + (1 : Rat)) = N3.frac (1918219005305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280804250247 : Int) * 1099511627776 * (1918219005305 : Int) = (-280804250247 : Int) * 1099511627776 * (1918219005305 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082F04LogDown - (1 : Rat)) / (q11EdgeS001G009082F04LogDown + (1 : Rat))) = N3.frac (-280804250247) (1918219005305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082F04LogDown = ((q11EdgeS001G009082F04LogDown - (1 : Rat)) / (q11EdgeS001G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082F04LogDown = N3.frac (-280804250247) (1918219005305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt23 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280804250247 : Int) * 1918219005305 = (-280804250247 : Int) * 1918219005305 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082F04LogDown = q11EdgeS001G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082F04LogH0 : Rat := ((52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668 : Rat) / 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125)
def q11EdgeS001G009082F04LogH1 : Rat := ((14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181 : Rat) / 42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375)
def q11EdgeS001G009082F04LogH2 : Rat := ((779144767196009932355984021399454068922546225831129600746389961994837384928 : Rat) / 3836011165600001692576095834225540084215627281357909110999297603601371828125)
def q11EdgeS001G009082F04LogH3 : Rat := ((151456925000553163336249118826178890112050453681367 : Rat) / 1042517811026162288365247881321225502644100423598125)
def q11EdgeS001G009082F04LogH4 : Rat := ((41184864918057357995622356 : Rat) / 364276851079017058196159475)
def q11EdgeS001G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F04LogP1 : Rat := ((78851026956779799561009 : Rat) / 3679564152313303618143025)
def q11EdgeS001G009082F04LogP2 : Rat := ((6217484452138814618347403338472557829113098081 : Rat) / 13539192350989120628120102354821110423949356150625)
def q11EdgeS001G009082F04LogP3 : Rat := ((490255034138956954971556083325020986250061699993338631359375760323729 : Rat) / 49818326825974047955533712132799221872930224433219598844146722124693140625)
def q11EdgeS001G009082F04LogP4 : Rat := ((38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561 : Rat) / 183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625)
def q11EdgeS001G009082F04LogP5 : Rat := ((3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049 : Rat) / 674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625)
def q11EdgeS001G009082F04LogP6 : Rat := ((240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441 : Rat) / 2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625)
theorem q11EdgeS001G009082F04LogH6_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 6 0 = q11EdgeS001G009082F04LogH6 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082F04LogH5_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 5 1 = q11EdgeS001G009082F04LogH5 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3679564152313303618143025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH6)) = q11EdgeS001G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 5 0 q11EdgeS001G009082F04LogH6 q11EdgeS001G009082F04LogH5 q11EdgeS001G009082F04LogH6_exact hBridge32
theorem q11EdgeS001G009082F04LogH4_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 4 2 = q11EdgeS001G009082F04LogH4 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH4 = N3.frac (41184864918057357995622356) (364276851079017058196159475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40475205675446339799573275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (1 : Int) * (40475205675446339799573275 : Int) = (78851026956779799561009 : Int) * 3679564152313303618143025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH5) = N3.frac (78851026956779799561009) (40475205675446339799573275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40475205675446339799573275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364276851079017058196159475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40475205675446339799573275 + (78851026956779799561009 : Int) * 9) * (364276851079017058196159475 : Int) = (41184864918057357995622356 : Int) * 9 * 40475205675446339799573275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH5)) = N3.frac (41184864918057357995622356) (364276851079017058196159475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364276851079017058196159475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364276851079017058196159475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41184864918057357995622356 : Int) * 364276851079017058196159475 = (41184864918057357995622356 : Int) * 364276851079017058196159475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH5)) = q11EdgeS001G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 4 1 q11EdgeS001G009082F04LogH5 q11EdgeS001G009082F04LogH4 q11EdgeS001G009082F04LogH5_exact hBridge32
theorem q11EdgeS001G009082F04LogH3_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 3 3 = q11EdgeS001G009082F04LogH3 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH3 = N3.frac (151456925000553163336249118826178890112050453681367) (1042517811026162288365247881321225502644100423598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH4 = N3.frac (41184864918057357995622356) (364276851079017058196159475) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364276851079017058196159475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148931115860880326909321125903032214663442917656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (41184864918057357995622356 : Int) * (148931115860880326909321125903032214663442917656875 : Int) = (360829877096119489561141846163810778372505146356 : Int) * 3679564152313303618143025 * 364276851079017058196159475 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH4) = N3.frac (360829877096119489561141846163810778372505146356) (148931115860880326909321125903032214663442917656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148931115860880326909321125903032214663442917656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1042517811026162288365247881321225502644100423598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148931115860880326909321125903032214663442917656875 + (360829877096119489561141846163810778372505146356 : Int) * 7) * (1042517811026162288365247881321225502644100423598125 : Int) = (151456925000553163336249118826178890112050453681367 : Int) * 7 * 148931115860880326909321125903032214663442917656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH4)) = N3.frac (151456925000553163336249118826178890112050453681367) (1042517811026162288365247881321225502644100423598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1042517811026162288365247881321225502644100423598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1042517811026162288365247881321225502644100423598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151456925000553163336249118826178890112050453681367 : Int) * 1042517811026162288365247881321225502644100423598125 = (151456925000553163336249118826178890112050453681367 : Int) * 1042517811026162288365247881321225502644100423598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH4)) = q11EdgeS001G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 3 2 q11EdgeS001G009082F04LogH4 q11EdgeS001G009082F04LogH3 q11EdgeS001G009082F04LogH4_exact hBridge32
theorem q11EdgeS001G009082F04LogH2_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 2 4 = q11EdgeS001G009082F04LogH2 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH2 = N3.frac (779144767196009932355984021399454068922546225831129600746389961994837384928) (3836011165600001692576095834225540084215627281357909110999297603601371828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH3 = N3.frac (151456925000553163336249118826178890112050453681367) (1042517811026162288365247881321225502644100423598125) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1042517811026162288365247881321225502644100423598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (151456925000553163336249118826178890112050453681367 : Int) * (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) = (11942534076009593840764854554346052079420769559547778546530441274563019303 : Int) * 3679564152313303618143025 * 1042517811026162288365247881321225502644100423598125 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH3) = N3.frac (11942534076009593840764854554346052079420769559547778546530441274563019303) (3836011165600001692576095834225540084215627281357909110999297603601371828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3836011165600001692576095834225540084215627281357909110999297603601371828125 + (11942534076009593840764854554346052079420769559547778546530441274563019303 : Int) * 5) * (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) = (779144767196009932355984021399454068922546225831129600746389961994837384928 : Int) * 5 * 3836011165600001692576095834225540084215627281357909110999297603601371828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH3)) = N3.frac (779144767196009932355984021399454068922546225831129600746389961994837384928) (3836011165600001692576095834225540084215627281357909110999297603601371828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (779144767196009932355984021399454068922546225831129600746389961994837384928 : Int) * 3836011165600001692576095834225540084215627281357909110999297603601371828125 = (779144767196009932355984021399454068922546225831129600746389961994837384928 : Int) * 3836011165600001692576095834225540084215627281357909110999297603601371828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH3)) = q11EdgeS001G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 2 3 q11EdgeS001G009082F04LogH3 q11EdgeS001G009082F04LogH2 q11EdgeS001G009082F04LogH3_exact hBridge32
theorem q11EdgeS001G009082F04LogH1_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 1 5 = q11EdgeS001G009082F04LogH1 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH1 = N3.frac (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181) (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH2 = N3.frac (779144767196009932355984021399454068922546225831129600746389961994837384928) (3836011165600001692576095834225540084215627281357909110999297603601371828125) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3836011165600001692576095834225540084215627281357909110999297603601371828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (779144767196009932355984021399454068922546225831129600746389961994837384928 : Int) * (14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125 : Int) = (61436365041406500459267340708381233757297087073944524028908737251771358502899374505859195953072352 : Int) * 3679564152313303618143025 * 3836011165600001692576095834225540084215627281357909110999297603601371828125 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH2) = N3.frac (61436365041406500459267340708381233757297087073944524028908737251771358502899374505859195953072352) (14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125 + (61436365041406500459267340708381233757297087073944524028908737251771358502899374505859195953072352 : Int) * 3) * (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 : Int) = (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181 : Int) * 3 * 14114849172815337976561849931782986783977169225756668836441081328698572362059169538269922861967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH2)) = N3.frac (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181) (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181 : Int) * 42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 = (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181 : Int) * 42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH2)) = q11EdgeS001G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 1 4 q11EdgeS001G009082F04LogH2 q11EdgeS001G009082F04LogH1 q11EdgeS001G009082F04LogH2_exact hBridge32
theorem q11EdgeS001G009082F04LogH0_exact : hsum (q11EdgeS001G009082F04LogY ^ 2) 0 6 = q11EdgeS001G009082F04LogH0 := by
  have hBridge1 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt2 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge6 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge8 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F04LogH0 = N3.frac (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668) (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F04LogH1 = N3.frac (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181) (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375) := rfl
  have hInt19 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78851026956779799561009 : Int) * (14299158267939557477939651953908130485249060486978502408527807540453886437567867661787500449826795181 : Int) * (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) = (375834438014854264870622783759703710078463612695576495975037533528966564487213974910556750400486950827713407982743052232543 : Int) * 3679564152313303618143025 * 42344547518446013929685549795348960351931507677270006509323243986095717086177508614809768585902734375 := rfl
  have hBridge23 : ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH1) = N3.frac (375834438014854264870622783759703710078463612695576495975037533528966564487213974910556750400486950827713407982743052232543) (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 + (375834438014854264870622783759703710078463612695576495975037533528966564487213974910556750400486950827713407982743052232543 : Int) * 1) * (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) = (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668 : Int) * 1 * 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH1)) = N3.frac (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668) (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668 : Int) * 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 = (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668 : Int) * 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F04LogY ^ 2) * q11EdgeS001G009082F04LogH1)) = q11EdgeS001G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 0 5 q11EdgeS001G009082F04LogH1 q11EdgeS001G009082F04LogH0 q11EdgeS001G009082F04LogH1_exact hBridge32
theorem q11EdgeS001G009082F04LogP0_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F04LogP0 := by
  have hBridge1 : q11EdgeS001G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082F04LogP1_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F04LogP1 := by
  have hBridge1 : q11EdgeS001G009082F04LogP1 = N3.frac (78851026956779799561009) (3679564152313303618143025) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78851026956779799561009 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP0 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78851026956779799561009 : Int) * 3679564152313303618143025 = (78851026956779799561009 : Int) * 3679564152313303618143025 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP0 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 0 q11EdgeS001G009082F04LogP0 q11EdgeS001G009082F04LogP1 q11EdgeS001G009082F04LogP0_exact hBridge19
theorem q11EdgeS001G009082F04LogP2_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F04LogP2 := by
  have hBridge1 : q11EdgeS001G009082F04LogP2 = N3.frac (6217484452138814618347403338472557829113098081) (13539192350989120628120102354821110423949356150625) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP1 = N3.frac (78851026956779799561009) (3679564152313303618143025) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13539192350989120628120102354821110423949356150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78851026956779799561009 : Int) * (78851026956779799561009 : Int) * (13539192350989120628120102354821110423949356150625 : Int) = (6217484452138814618347403338472557829113098081 : Int) * 3679564152313303618143025 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP1 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (6217484452138814618347403338472557829113098081) (13539192350989120628120102354821110423949356150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13539192350989120628120102354821110423949356150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13539192350989120628120102354821110423949356150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6217484452138814618347403338472557829113098081 : Int) * 13539192350989120628120102354821110423949356150625 = (6217484452138814618347403338472557829113098081 : Int) * 13539192350989120628120102354821110423949356150625 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP1 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 1 q11EdgeS001G009082F04LogP1 q11EdgeS001G009082F04LogP2 q11EdgeS001G009082F04LogP1_exact hBridge19
theorem q11EdgeS001G009082F04LogP3_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F04LogP3 := by
  have hBridge1 : q11EdgeS001G009082F04LogP3 = N3.frac (490255034138956954971556083325020986250061699993338631359375760323729) (49818326825974047955533712132799221872930224433219598844146722124693140625) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP2 = N3.frac (6217484452138814618347403338472557829113098081) (13539192350989120628120102354821110423949356150625) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (13539192350989120628120102354821110423949356150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49818326825974047955533712132799221872930224433219598844146722124693140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6217484452138814618347403338472557829113098081 : Int) * (78851026956779799561009 : Int) * (49818326825974047955533712132799221872930224433219598844146722124693140625 : Int) = (490255034138956954971556083325020986250061699993338631359375760323729 : Int) * 13539192350989120628120102354821110423949356150625 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP2 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (490255034138956954971556083325020986250061699993338631359375760323729) (49818326825974047955533712132799221872930224433219598844146722124693140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49818326825974047955533712132799221872930224433219598844146722124693140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49818326825974047955533712132799221872930224433219598844146722124693140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490255034138956954971556083325020986250061699993338631359375760323729 : Int) * 49818326825974047955533712132799221872930224433219598844146722124693140625 = (490255034138956954971556083325020986250061699993338631359375760323729 : Int) * 49818326825974047955533712132799221872930224433219598844146722124693140625 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP2 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 2 q11EdgeS001G009082F04LogP2 q11EdgeS001G009082F04LogP3 q11EdgeS001G009082F04LogP2_exact hBridge19
theorem q11EdgeS001G009082F04LogP4_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F04LogP4 := by
  have hBridge1 : q11EdgeS001G009082F04LogP4 = N3.frac (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561) (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP3 = N3.frac (490255034138956954971556083325020986250061699993338631359375760323729) (49818326825974047955533712132799221872930224433219598844146722124693140625) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (49818326825974047955533712132799221872930224433219598844146722124693140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490255034138956954971556083325020986250061699993338631359375760323729 : Int) * (78851026956779799561009 : Int) * (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 : Int) = (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561 : Int) * 49818326825974047955533712132799221872930224433219598844146722124693140625 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP3 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561) (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561 : Int) * 183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 = (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561 : Int) * 183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP3 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 3 q11EdgeS001G009082F04LogP3 q11EdgeS001G009082F04LogP4 q11EdgeS001G009082F04LogP3_exact hBridge19
theorem q11EdgeS001G009082F04LogP5_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F04LogP5 := by
  have hBridge1 : q11EdgeS001G009082F04LogP5 = N3.frac (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049) (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP4 = N3.frac (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561) (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38657112912587895766589857881318978709927795252981439780508254723577672764255643473925882561 : Int) * (78851026956779799561009 : Int) * (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 : Int) = (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049 : Int) * 183309729517082311383920128984194633558145054879956738135598458814267173533235968029479517687890625 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP4 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049) (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049 : Int) * 674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 = (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049 : Int) * 674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP4 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 4 q11EdgeS001G009082F04LogP4 q11EdgeS001G009082F04LogP5 q11EdgeS001G009082F04LogP4_exact hBridge19
theorem q11EdgeS001G009082F04LogP6_exact : (q11EdgeS001G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F04LogP6 := by
  have hBridge1 : q11EdgeS001G009082F04LogP6 = N3.frac (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441) (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625) := rfl
  have hBridge2 : q11EdgeS001G009082F04LogP5 = N3.frac (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049) (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625) := rfl
  have hBridge3 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hInt4 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge8 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge10 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge9.trans hBridge8
  have hInt11 : (674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3048153052341748640489806554505005659795710926726390259388909277428602510242415396701135655291119533274870688664049 : Int) * (78851026956779799561009 : Int) * (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 : Int) = (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441 : Int) * 674499909501303946100095170866024209250786771510276973481952102334993302096836113576798147028571606122802435618091806640625 * 3679564152313303618143025 := rfl
  have hBridge15 : (q11EdgeS001G009082F04LogP5 * (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441) (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441 : Int) * 2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 = (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441 : Int) * 2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 := rfl
  have hBridge19 : (q11EdgeS001G009082F04LogP5 * (q11EdgeS001G009082F04LogY ^ 2)) = q11EdgeS001G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04LogY ^ 2) 5 q11EdgeS001G009082F04LogP5 q11EdgeS001G009082F04LogP6 q11EdgeS001G009082F04LogP5_exact hBridge19
def q11EdgeS001G009082F04LogPositive : QI := ⟨((132765631357 : Rat) / 34359738368), ((2124250101745 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F04LogPositive_exact : logPos q11EdgeS001G009082F04LogArgument q11EdgeS001G009082F04LogK = q11EdgeS001G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082F04LogArgument q11EdgeS001G009082F04LogK q11EdgeS001G009082F04LogDown q11EdgeS001G009082F04LogUp q11EdgeS001G009082F04LogY q11EdgeS001G009082F04LogH0 q11EdgeS001G009082F04LogP6 q11EdgeS001G009082F04LogPositive
    q11EdgeS001G009082F04LogDown_exact q11EdgeS001G009082F04LogUp_exact q11EdgeS001G009082F04LogY_exact q11EdgeS001G009082F04LogH0_exact q11EdgeS001G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04LogDown = N3.frac (818707377529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F04LogUp = N3.frac (409353688765) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082F04LogY = N3.frac (-280804250247) (1918219005305) := rfl
  have hBridge7 : q11EdgeS001G009082F04LogH0 = N3.frac (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668) (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125) := rfl
  have hBridge8 : q11EdgeS001G009082F04LogP6 = N3.frac (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441) (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818707377529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818707377528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918219005305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918219005304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280804250247 : Int) * 1 < (0 : Int) * 1918219005305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280804250246 rfl
  have hBridge16 : q11EdgeS001G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082F04LogY) = N3.frac (280804250247) (1918219005305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280804250247) (1918219005305))
  have hInt18 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280804250247 : Int) * (52312327469615258114577950940443567822389045018986903454085349413323450825943594720324014071600500622283500950575812163560668 : Int) * (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) = (-14689523893780855228415444334668804611979650246902947303936611131155312921681864011752612424285256352550175425504752737521756311638484996 : Int) * 1918219005305 * 51936493031600403849707328156683864112310581406291326958110311879794484261456380745413457321200013671455787542593069111328125 := rfl
  have hBridge22 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0) = N3.frac (-14689523893780855228415444334668804611979650246902947303936611131155312921681864011752612424285256352550175425504752737521756311638484996) (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14689523893780855228415444334668804611979650246902947303936611131155312921681864011752612424285256352550175425504752737521756311638484996 : Int) * (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) = (-29379047787561710456830888669337609223959300493805894607873222262310625843363728023505224848570512705100350851009505475043512623276969992 : Int) * 1 * 99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) = N3.frac (-29379047787561710456830888669337609223959300493805894607873222262310625843363728023505224848570512705100350851009505475043512623276969992) (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4760761930836398989442293182432761472441128795142901909727208999138284707005197676609518631473553088807408258746884837484464532813679102562482848181861572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280804250247 : Int) * (240349998498589849387542428661797058231426501981288094960933021211687903995676114169658071983692158516442740189407100458256310922880465441 : Int) * (4760761930836398989442293182432761472441128795142901909727208999138284707005197676609518631473553088807408258746884837484464532813679102562482848181861572265625 : Int) = (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 1918219005305 * 2481865687739565459409951846094198279190961472092003728604048452702119865052140445125355118515427167118596540427724983703833344505941818926025390625 := rfl
  have hBridge32 : ((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) = N3.frac (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927) (4760761930836398989442293182432761472441128795142901909727208999138284707005197676609518631473553088807408258746884837484464532813679102562482848181861572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918219005305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280804250247 : Int) * (-280804250247 : Int) * (3679564152313303618143025 : Int) = (78851026956779799561009 : Int) * 1918219005305 * 1918219005305 := rfl
  have hBridge37 : (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) = N3.frac (78851026956779799561009) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082F04LogY ^ 2) = (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogY) := pow_two q11EdgeS001G009082F04LogY
  have hBridge39 : (q11EdgeS001G009082F04LogY ^ 2) = N3.frac (78851026956779799561009) (3679564152313303618143025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3679564152313303618143025 - (78851026956779799561009 : Int) * 1) * (3679564152313303618143025 : Int) = (3600713125356523818582016 : Int) * 1 * 3679564152313303618143025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2)) = N3.frac (3600713125356523818582016) (3679564152313303618143025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4760761930836398989442293182432761472441128795142901909727208999138284707005197676609518631473553088807408258746884837484464532813679102562482848181861572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679564152313303618143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4658741432808884628211651861727851508904171833871377509673622121194269354647429745473016648118162454927038279513280467656420827744663193327880057651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3600713125356523818582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 3679564152313303618143025 * (4658741432808884628211651861727851508904171833871377509673622121194269354647429745473016648118162454927038279513280467656420827744663193327880057651200000000000 : Int) = (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 4760761930836398989442293182432761472441128795142901909727208999138284707005197676609518631473553088807408258746884837484464532813679102562482848181861572265625 * (3600713125356523818582016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))) = N3.frac (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927) (4658741432808884628211651861727851508904171833871377509673622121194269354647429745473016648118162454927038279513280467656420827744663193327880057651200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4658741432808884628211651861727851508904171833871377509673622121194269354647429745473016648118162454927038279513280467656420827744663193327880057651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * (2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 : Int) = (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 1 * 4658741432808884628211651861727851508904171833871377509673622121194269354647429745473016648118162454927038279513280467656420827744663193327880057651200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2)))) = N3.frac (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927) (2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G009082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409353688765 : Int) * 1099511627776 - (818707377529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818707377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818707377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818707377529 : Int) = (1 : Int) * 1099511627776 * (818707377529 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) / q11EdgeS001G009082F04LogDown) = N3.frac (1) (818707377529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29379047787561710456830888669337609223959300493805894607873222262310625843363728023505224848570512705100350851009505475043512623276969992 : Int) * 2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 - (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125) * (35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000 : Int) = (-10578552298954365326617642768188426325943010882128232225581848425208857622782910847968123010929445263092209954643201458484215174070051805605732817927584790180863 : Int) * 99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 * 2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) = N3.frac (-10578552298954365326617642768188426325943010882128232225581848425208857622782910847968123010929445263092209954643201458484215174070051805605732817927584790180863) (35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10578552298954365326617642768188426325943010882128232225581848425208857622782910847968123010929445263092209954643201458484215174070051805605732817927584790180863 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000) * (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Int) = (6768075532123744670087709690748103391263659477195437839713785119757596920358894219099467957069227707880728584337748957888503012991598574283840038859444981449841756859101 : Int) * 35872309032628411637229719335304456618562123120809606824486890333195874030785209040142228190509850902938194752252259600954440373633906588624676443914240000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogK : Rat) * L2.lo)) = N3.frac (6768075532123744670087709690748103391263659477195437839713785119757596920358894219099467957069227707880728584337748957888503012991598574283840038859444981449841756859101) (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29379047787561710456830888669337609223959300493805894607873222262310625843363728023505224848570512705100350851009505475043512623276969992 : Int) * 2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 + (67491301125264098344033503822277406468345918702141463528811735776932569354864746769257207859732232583062779480392675615638873509655565735762399213927 : Int) * 99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125) * (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) = (-52892761484378166259797542695960972041084333814515889647779456742607280804266938559191444052181616305062285955424339252440603825541872507541706966330514471959557 : Int) * 99625568002106590604821883732083341004860190270402377266634893856522700327836336224112356543633360113812321851238287351118956244970703125 * 2329370716404442314105825930863925754452085916935688754836811060597134677323714872736508324059081227463519139756640233828210413872331596663940028825600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) = N3.frac (-52892761484378166259797542695960972041084333814515889647779456742607280804266938559191444052181616305062285955424339252440603825541872507541706966330514471959557) (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818707377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52892761484378166259797542695960972041084333814515889647779456742607280804266938559191444052181616305062285955424339252440603825541872507541706966330514471959557 : Int) * 818707377529 + (1 : Int) * 179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000) * (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) = (-52892761484159087318913333100695041365610714678227997017116434351761405224830806046326335294409828683694274753528190895201361779448506037869871249517714471959557 : Int) * 179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 * 818707377529 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) / q11EdgeS001G009082F04LogDown)) = N3.frac (-52892761484159087318913333100695041365610714678227997017116434351761405224830806046326335294409828683694274753528190895201361779448506037869871249517714471959557) (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52892761484159087318913333100695041365610714678227997017116434351761405224830806046326335294409828683694274753528190895201361779448506037869871249517714471959557 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000) * (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Int) = (6768075532227384702463208226013981737095898064231300123008215505186377888071964091204059324072752648339430165054576222774321957654384910008326621391956960713547794879779 : Int) * 179361545163142058186148596676522283092810615604048034122434451665979370153926045200711140952549254514690973761261298004772201868169532943123382219571200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) / q11EdgeS001G009082F04LogDown)) + ((q11EdgeS001G009082F04LogK : Rat) * L2.hi)) = N3.frac (6768075532227384702463208226013981737095898064231300123008215505186377888071964091204059324072752648339430165054576222774321957654384910008326621391956960713547794879779) (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248500203424 : Int) * 1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 ≤ (6768075532123744670087709690748103391263659477195437839713785119757596920358894219099467957069227707880728584337748957888503012991598574283840038859444981449841756859101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413092667351569398041472570524546770952143168575913320383877126144397161910397973671045197819508037620074947602567483215860352690123350039455458917634581765753589989376 rfl
  have hInt115 : (6768075532123744670087709690748103391263659477195437839713785119757596920358894219099467957069227707880728584337748957888503012991598574283840038859444981449841756859101 : Int) * 1099511627776 < ((4248500203424 : Int)+1) * 1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338484922132239763932634818894616149876085499432368262843021815906182624749036061492149538045230775999954093034749880111993181178719745108233820570365418234246410010623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogK : Rat) * L2.lo))) = N3.frac (4248500203424) 1099511627776 := root129_rdn_cert (4248500203424 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248500203490 : Int)-1) * 1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 < (6768075532227384702463208226013981737095898064231300123008215505186377888071964091204059324072752648339430165054576222774321957654384910008326621391956960713547794879779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513970050845708439414133234673871166916469740860815368149479422422666216790574545426110180171940269701186235001653491904052055335984787633267054654618404241166517141503 rfl
  have hInt119 : (6768075532227384702463208226013981737095898064231300123008215505186377888071964091204059324072752648339430165054576222774321957654384910008326621391956960713547794879779 : Int) * 1099511627776 ≤ (4248500203490 : Int) * 1751577589483809161974107389419162920828228668008281583226898942050579786659434035163194735864738813620029040637317363327853533868843095147689279488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237607538638100722559974154745291753911758927147466215077419519627913569868859489737084555692798543918842805635663871423801478532858307514422224833381595758833482858496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) / q11EdgeS001G009082F04LogDown)) + ((q11EdgeS001G009082F04LogK : Rat) * L2.hi))) = N3.frac (4248500203490) 1099511627776 := root129_rup_cert (4248500203490 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082F04LogPositive.lo = N3.frac (132765631357) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G009082F04LogPositive.hi = N3.frac (2124250101745) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248500203424 : Int) * 34359738368 = (132765631357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogK : Rat) * L2.lo))) = q11EdgeS001G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248500203490 : Int) * 549755813888 = (2124250101745 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082F04LogY * q11EdgeS001G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F04LogY) * q11EdgeS001G009082F04LogP6) / ((1 : Rat) - (q11EdgeS001G009082F04LogY ^ 2))))) + ((q11EdgeS001G009082F04LogUp - q11EdgeS001G009082F04LogDown) / q11EdgeS001G009082F04LogDown)) + ((q11EdgeS001G009082F04LogK : Rat) * L2.hi))) = q11EdgeS001G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082F04LogValue : QI := ⟨((132765631357 : Rat) / 34359738368), ((2124250101745 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F04LogValue_exact : logI q11EdgeS001G009082F04LogArgument = q11EdgeS001G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082F04LogArgument q11EdgeS001G009082F04LogK q11EdgeS001G009082F04LogPositive q11EdgeS001G009082F04LogValue q11EdgeS001G009082F04LogK_exact q11EdgeS001G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04LogArgument = N3.frac (1194816362851172165710999206056986443710006441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (1194816362851172165710999206056986443710006441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194816362851172165710999206056986443710006440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F04LogPositive.lo = N3.frac (132765631357) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G009082F04LogPositive.hi = N3.frac (2124250101745) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082F04LogValue.lo = N3.frac (132765631357) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G009082F04LogValue.hi = N3.frac (2124250101745) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (132765631357 : Int) * 34359738368 = (132765631357 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G009082F04LogPositive.lo = q11EdgeS001G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124250101745 : Int) * 549755813888 = (2124250101745 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082F04LogPositive.hi = q11EdgeS001G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082F04AtanMagnitude : Rat := ((34563379572452577643021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082F04AtanReduced : Rat := ((434919971650000000000 : Rat) / 34563379572452577643021)
def q11EdgeS001G009082F04AtanRatio : Rat := ((434919971650000000000 : Rat) / 34563379572452577643021)
def q11EdgeS001G009082F04AtanDown : Rat := ((13835440049 : Rat) / 1099511627776)
def q11EdgeS001G009082F04AtanUp : Rat := ((6917720025 : Rat) / 549755813888)
def q11EdgeS001G009082F04AtanIndex : Nat := 0
theorem q11EdgeS001G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082F04AtanArgument = q11EdgeS001G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082F04AtanArgument = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (34563379572452577643021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34563379572452577643021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082F04AtanMagnitude = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34563379572452577643021 : Int) * 434919971650000000000 = (34563379572452577643021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082F04AtanArgument = q11EdgeS001G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082F04AtanMagnitude = q11EdgeS001G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G009082F04AtanMagnitude = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (34563379572452577643021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34128459600802577643020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (34563379572452577643021 : Int) = (434919971650000000000 : Int) * 1 * (34563379572452577643021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082F04AtanMagnitude) = N3.frac (434919971650000000000) (34563379572452577643021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082F04AtanReduced = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hInt14 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 34563379572452577643021 = (434919971650000000000 : Int) * 34563379572452577643021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082F04AtanMagnitude) = q11EdgeS001G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082F04AtanIndex_exact : atIdx q11EdgeS001G009082F04AtanReduced = q11EdgeS001G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G009082F04AtanReduced = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34563379572452577643021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34563379572452577643020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 34563379572452577643021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31084019799252577643020 rfl
  have hBridge13 : q11EdgeS001G009082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082F04AtanIndex]
theorem q11EdgeS001G009082F04AtanRatio_exact : (q11EdgeS001G009082F04AtanReduced - (q11EdgeS001G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082F04AtanReduced * ((q11EdgeS001G009082F04AtanIndex : Rat) / 4)) = q11EdgeS001G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G009082F04AtanReduced = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 34563379572452577643021) * (34563379572452577643021 : Int) = (434919971650000000000 : Int) * 34563379572452577643021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082F04AtanReduced - ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (34563379572452577643021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34563379572452577643021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082F04AtanReduced * ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082F04AtanReduced * ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (34563379572452577643021 : Int) = (434919971650000000000 : Int) * 34563379572452577643021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F04AtanReduced - ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F04AtanReduced * ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (34563379572452577643021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082F04AtanRatio = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hInt35 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34563379572452577643021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 34563379572452577643021 = (434919971650000000000 : Int) * 34563379572452577643021 := rfl
  have hBridge38 : ((q11EdgeS001G009082F04AtanReduced - ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F04AtanReduced * ((q11EdgeS001G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082F04AtanDown_exact : rdn q11EdgeS001G009082F04AtanRatio = q11EdgeS001G009082F04AtanDown := by
  have hBridge1 : q11EdgeS001G009082F04AtanRatio = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hInt2 : 0 < (34563379572452577643021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13835440049 : Int) * 34563379572452577643021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15684382674865231251971 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((13835440049 : Int)+1) * 34563379572452577643021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18878996897587346391049 rfl
  have hBridge5 : (rdn q11EdgeS001G009082F04AtanRatio) = N3.frac (13835440049) 1099511627776 := root129_rdn_cert (13835440049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13835440049 : Int) * 1099511627776 = (13835440049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082F04AtanRatio) = q11EdgeS001G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082F04AtanUp_exact : rup q11EdgeS001G009082F04AtanRatio = q11EdgeS001G009082F04AtanUp := by
  have hBridge1 : q11EdgeS001G009082F04AtanRatio = N3.frac (434919971650000000000) (34563379572452577643021) := rfl
  have hInt2 : 0 < (34563379572452577643021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13835440050 : Int)-1) * 34563379572452577643021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684382674865231251970 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (13835440050 : Int) * 34563379572452577643021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18878996897587346391050 rfl
  have hBridge5 : (rup q11EdgeS001G009082F04AtanRatio) = N3.frac (13835440050) 1099511627776 := root129_rup_cert (13835440050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F04AtanUp = N3.frac (6917720025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13835440050 : Int) * 549755813888 = (6917720025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082F04AtanRatio) = q11EdgeS001G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082F04AtanH0 : Rat := ((8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082F04AtanH1 : Rat := ((2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082F04AtanH2 : Rat := ((1224286551858045679555232431832656611243590229368925372900412033687718101093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082F04AtanH3 : Rat := ((144670845691203458705051044769277029790808670116735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082F04AtanH4 : Rat := ((13296461241148775663666327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F04AtanP1 : Rat := ((191419401349473122401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082F04AtanP2 : Rat := ((36641387212990672633329666882704328004801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082F04AtanP3 : Rat := ((7013872404924913972486983064675739393470418274915271988647201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082F04AtanP4 : Rat := ((1342591256892316372061309474458712872870849549833199675781058131339310957479049601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082F04AtanP5 : Rat := ((256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082F04AtanP6 : Rat := ((49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082F04AtanH6_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 6 0 = q11EdgeS001G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082F04AtanH5_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 5 1 = q11EdgeS001G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-191419401349473122401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH6)) = q11EdgeS001G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 5 0 q11EdgeS001G009082F04AtanH6 q11EdgeS001G009082F04AtanH5 q11EdgeS001G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_031846bba31a94c7 : q11EdgeS001G009082F04AtanH4 = N3.frac (13296461241148775663666327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanH4_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 4 2 = q11EdgeS001G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH4 = N3.frac (13296461241148775663666327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_031846bba31a94c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-191419401349473122401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-191419401349473122401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH5) = N3.frac (-191419401349473122401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-191419401349473122401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296461241148775663666327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH5)) = N3.frac (13296461241148775663666327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296461241148775663666327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296461241148775663666327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH5)) = q11EdgeS001G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 4 1 q11EdgeS001G009082F04AtanH5 q11EdgeS001G009082F04AtanH4 q11EdgeS001G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52c73806a72d692b : q11EdgeS001G009082F04AtanH3 = N3.frac (144670845691203458705051044769277029790808670116735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanH3_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 3 3 = q11EdgeS001G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH3 = N3.frac (144670845691203458705051044769277029790808670116735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52c73806a72d692b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH4 = N3.frac (13296461241148775663666327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_031846bba31a94c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-191419401349473122401 : Int) * (13296461241148775663666327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2545200650847171016250524233569879304093091127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH4) = N3.frac (-2545200650847171016250524233569879304093091127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2545200650847171016250524233569879304093091127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144670845691203458705051044769277029790808670116735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH4)) = N3.frac (144670845691203458705051044769277029790808670116735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144670845691203458705051044769277029790808670116735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144670845691203458705051044769277029790808670116735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH4)) = q11EdgeS001G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 3 2 q11EdgeS001G009082F04AtanH4 q11EdgeS001G009082F04AtanH3 q11EdgeS001G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91776d1793956226 : q11EdgeS001G009082F04AtanH2 = N3.frac (1224286551858045679555232431832656611243590229368925372900412033687718101093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanH2_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 2 4 = q11EdgeS001G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH2 = N3.frac (1224286551858045679555232431832656611243590229368925372900412033687718101093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91776d1793956226
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH3 = N3.frac (144670845691203458705051044769277029790808670116735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52c73806a72d692b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-191419401349473122401 : Int) * (144670845691203458705051044769277029790808670116735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-27692806674932169198547236437184044971222233175713015572212761613480735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH3) = N3.frac (-27692806674932169198547236437184044971222233175713015572212761613480735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-27692806674932169198547236437184044971222233175713015572212761613480735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224286551858045679555232431832656611243590229368925372900412033687718101093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH3)) = N3.frac (1224286551858045679555232431832656611243590229368925372900412033687718101093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224286551858045679555232431832656611243590229368925372900412033687718101093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224286551858045679555232431832656611243590229368925372900412033687718101093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH3)) = q11EdgeS001G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 2 3 q11EdgeS001G009082F04AtanH3 q11EdgeS001G009082F04AtanH2 q11EdgeS001G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69ea187900a88c76 : q11EdgeS001G009082F04AtanH1 = N3.frac (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanH1_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 1 5 = q11EdgeS001G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH1 = N3.frac (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69ea187900a88c76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH2 = N3.frac (1224286551858045679555232431832656611243590229368925372900412033687718101093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91776d1793956226
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-191419401349473122401 : Int) * (1224286551858045679555232431832656611243590229368925372900412033687718101093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-234352198836877785002485570265035427652796799445385383949232625971155083000360748646657280884293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH2) = N3.frac (-234352198836877785002485570265035427652796799445385383949232625971155083000360748646657280884293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-234352198836877785002485570265035427652796799445385383949232625971155083000360748646657280884293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH2)) = N3.frac (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH2)) = q11EdgeS001G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 1 4 q11EdgeS001G009082F04AtanH2 q11EdgeS001G009082F04AtanH1 q11EdgeS001G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_081a3ebb12eaea1d : q11EdgeS001G009082F04AtanH0 = N3.frac (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanH0_exact : hsum (-q11EdgeS001G009082F04AtanDown ^ 2) 0 6 = q11EdgeS001G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge8 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (-191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F04AtanH0 = N3.frac (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_081a3ebb12eaea1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F04AtanH1 = N3.frac (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69ea187900a88c76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-191419401349473122401 : Int) * (2466830674289814267381247585055567656938470926522488563904883824408692628193639474527874553130860987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-472199250903073365641997876576116191630345652770644800962396605815555297371206210525182656374797310138483346480366669787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH1) = N3.frac (-472199250903073365641997876576116191630345652770644800962396605815555297371206210525182656374797310138483346480366669787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-472199250903073365641997876576116191630345652770644800962396605815555297371206210525182656374797310138483346480366669787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH1)) = N3.frac (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F04AtanDown ^ 2)) * q11EdgeS001G009082F04AtanH1)) = q11EdgeS001G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F04AtanDown ^ 2) 0 5 q11EdgeS001G009082F04AtanH1 q11EdgeS001G009082F04AtanH0 q11EdgeS001G009082F04AtanH1_exact hBridge33
theorem q11EdgeS001G009082F04AtanP0_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ca6c5d8a9ab8fdd : q11EdgeS001G009082F04AtanP1 = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP1_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP1 = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ca6c5d8a9ab8fdd
  have hBridge2 : q11EdgeS001G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP0 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191419401349473122401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (191419401349473122401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP0 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 0 q11EdgeS001G009082F04AtanP0 q11EdgeS001G009082F04AtanP1 q11EdgeS001G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23874bf21b3dadba : q11EdgeS001G009082F04AtanP2 = N3.frac (36641387212990672633329666882704328004801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP2_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP2 = N3.frac (36641387212990672633329666882704328004801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23874bf21b3dadba
  have hBridge2 : q11EdgeS001G009082F04AtanP1 = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ca6c5d8a9ab8fdd
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191419401349473122401 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36641387212990672633329666882704328004801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP1 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (36641387212990672633329666882704328004801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36641387212990672633329666882704328004801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36641387212990672633329666882704328004801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP1 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 1 q11EdgeS001G009082F04AtanP1 q11EdgeS001G009082F04AtanP2 q11EdgeS001G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4047d3a751442688 : q11EdgeS001G009082F04AtanP3 = N3.frac (7013872404924913972486983064675739393470418274915271988647201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP3_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP3 = N3.frac (7013872404924913972486983064675739393470418274915271988647201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4047d3a751442688
  have hBridge2 : q11EdgeS001G009082F04AtanP2 = N3.frac (36641387212990672633329666882704328004801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23874bf21b3dadba
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36641387212990672633329666882704328004801 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7013872404924913972486983064675739393470418274915271988647201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP2 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (7013872404924913972486983064675739393470418274915271988647201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7013872404924913972486983064675739393470418274915271988647201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7013872404924913972486983064675739393470418274915271988647201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP2 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 2 q11EdgeS001G009082F04AtanP2 q11EdgeS001G009082F04AtanP3 q11EdgeS001G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e01cd519c97c20e : q11EdgeS001G009082F04AtanP4 = N3.frac (1342591256892316372061309474458712872870849549833199675781058131339310957479049601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP4_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP4 = N3.frac (1342591256892316372061309474458712872870849549833199675781058131339310957479049601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e01cd519c97c20e
  have hBridge2 : q11EdgeS001G009082F04AtanP3 = N3.frac (7013872404924913972486983064675739393470418274915271988647201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4047d3a751442688
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7013872404924913972486983064675739393470418274915271988647201 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1342591256892316372061309474458712872870849549833199675781058131339310957479049601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP3 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (1342591256892316372061309474458712872870849549833199675781058131339310957479049601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1342591256892316372061309474458712872870849549833199675781058131339310957479049601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1342591256892316372061309474458712872870849549833199675781058131339310957479049601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP3 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 3 q11EdgeS001G009082F04AtanP3 q11EdgeS001G009082F04AtanP4 q11EdgeS001G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55c825217d64f76e : q11EdgeS001G009082F04AtanP5 = N3.frac (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP5_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP5 = N3.frac (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55c825217d64f76e
  have hBridge2 : q11EdgeS001G009082F04AtanP4 = N3.frac (1342591256892316372061309474458712872870849549833199675781058131339310957479049601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e01cd519c97c20e
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1342591256892316372061309474458712872870849549833199675781058131339310957479049601 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP4 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP4 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 4 q11EdgeS001G009082F04AtanP4 q11EdgeS001G009082F04AtanP5 q11EdgeS001G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3e4aed334d8d3cf : q11EdgeS001G009082F04AtanP6 = N3.frac (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanP6_exact : (q11EdgeS001G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G009082F04AtanP6 = N3.frac (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c3e4aed334d8d3cf
  have hBridge2 : q11EdgeS001G009082F04AtanP5 = N3.frac (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55c825217d64f76e
  have hBridge3 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13835440049 : Int) * (13835440049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (191419401349473122401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F04AtanDown ^ 2) = (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanDown) := pow_two q11EdgeS001G009082F04AtanDown
  have hBridge10 : (q11EdgeS001G009082F04AtanDown ^ 2) = N3.frac (191419401349473122401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256998014651363880096909909246309879999777918231899488845117894074857474844215496978785408603423212001 : Int) * (191419401349473122401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F04AtanP5 * (q11EdgeS001G009082F04AtanDown ^ 2)) = N3.frac (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F04AtanP5 * (q11EdgeS001G009082F04AtanDown ^ 2)) = q11EdgeS001G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F04AtanDown ^ 2) 5 q11EdgeS001G009082F04AtanP5 q11EdgeS001G009082F04AtanP6 q11EdgeS001G009082F04AtanP5_exact hBridge19
def q11EdgeS001G009082F04AtanSeries : QI := ⟨((1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Rat) / (45045 * 2 ^ 520)), ((1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082F04AtanShifted : QI := ⟨((1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Rat) / (45045 * 2 ^ 520)), ((1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082F04AtanPositive : QI := ⟨((4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G009082F04AtanValue : QI := ⟨((856637058143 : Rat) / 549755813888), ((26769908067 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_d01821765ef36312 : q11EdgeS001G009082F04AtanSeries.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c7fa212d9dcdd63 : q11EdgeS001G009082F04AtanSeries.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanSeries_exact : atser q11EdgeS001G009082F04AtanRatio = q11EdgeS001G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082F04AtanRatio q11EdgeS001G009082F04AtanDown q11EdgeS001G009082F04AtanUp q11EdgeS001G009082F04AtanH0 q11EdgeS001G009082F04AtanP6 q11EdgeS001G009082F04AtanSeries
    q11EdgeS001G009082F04AtanDown_exact q11EdgeS001G009082F04AtanUp_exact q11EdgeS001G009082F04AtanH0_exact q11EdgeS001G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04AtanDown = N3.frac (13835440049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F04AtanUp = N3.frac (6917720025) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082F04AtanH0 = N3.frac (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_081a3ebb12eaea1d
  have hBridge7 : q11EdgeS001G009082F04AtanP6 = N3.frac (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c3e4aed334d8d3cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13835440049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13835440049 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13835440049 : Int) * (8947023628320235189792117933113860028360800226500488827157272273807528454990983533181195966459302788615266007539089697878053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (123786009026611072541948984436334602313363291275413134237328763638633972903889347508874639048068298530225032573494657539025324794344597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) = N3.frac (123786009026611072541948984436334602313363291275413134237328763638633972903889347508874639048068298530225032573494657539025324794344597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13835440049 : Int) * (49194406112567196392256397389590683145844823591715189518012228626089886922350317709458713404895636591904350036230045134401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) = N3.frac (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat)) = N3.frac (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((123786009026611072541948984436334602313363291275413134237328763638633972903889347508874639048068298530225032573494657539025324794344597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) - ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat))) = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((123786009026611072541948984436334602313363291275413134237328763638633972903889347508874639048068298530225032573494657539025324794344597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (680626256516582591169072473920401993313290780260156357659131394805148267799366938845319029554106243168983313668571767429569183025649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1945425331451155791060739311826009352364209808112080955541774656157468910767387612475241857422469483141259900320357549864965886001028720589233737193990769577721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) + ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat))) = N3.frac (1945425331451155791060739311826009352364209808112080955541774656157468910767387612475241857422469483141259900320357549864965886001028720589233737193990769577721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6917720025 : Int) * 1099511627776 - (13835440049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082F04AtanUp - q11EdgeS001G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1945425331451155791060739311826009352364209808112080955541774656157468910767387612475241857422469483141259900320357549864965886001028720589233737193990769577721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) + ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F04AtanUp - q11EdgeS001G009082F04AtanDown)) = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082F04AtanSeries.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d01821765ef36312
  have hBridge52 : q11EdgeS001G009082F04AtanSeries.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c7fa212d9dcdd63
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) - ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat))) = q11EdgeS001G009082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanH0) + ((q11EdgeS001G009082F04AtanDown * q11EdgeS001G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F04AtanUp - q11EdgeS001G009082F04AtanDown)) = q11EdgeS001G009082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ee05dd55802649e3 : q11EdgeS001G009082F04AtanShifted.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03d68222cbb88ac5 : q11EdgeS001G009082F04AtanShifted.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanShifted_exact : atanS q11EdgeS001G009082F04AtanReduced = q11EdgeS001G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082F04AtanReduced q11EdgeS001G009082F04AtanRatio q11EdgeS001G009082F04AtanIndex q11EdgeS001G009082F04AtanSeries q11EdgeS001G009082F04AtanShifted
    q11EdgeS001G009082F04AtanIndex_exact q11EdgeS001G009082F04AtanRatio_exact q11EdgeS001G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04AtanSeries.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d01821765ef36312
  have hBridge5 : q11EdgeS001G009082F04AtanSeries.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c7fa212d9dcdd63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082F04AtanSeries.lo) = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082F04AtanSeries.hi) = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082F04AtanShifted.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee05dd55802649e3
  have hBridge17 : q11EdgeS001G009082F04AtanShifted.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03d68222cbb88ac5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082F04AtanSeries.lo) = q11EdgeS001G009082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082F04AtanSeries.hi) = q11EdgeS001G009082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7f3bb87b76b9e90e : q11EdgeS001G009082F04AtanPositive.lo = N3.frac (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c4ab8e6485820e7 : q11EdgeS001G009082F04AtanPositive.hi = N3.frac (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F04AtanPositive_exact : atanP q11EdgeS001G009082F04AtanMagnitude = q11EdgeS001G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082F04AtanMagnitude q11EdgeS001G009082F04AtanReduced q11EdgeS001G009082F04AtanShifted q11EdgeS001G009082F04AtanPositive
    q11EdgeS001G009082F04AtanReduced_exact q11EdgeS001G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04AtanMagnitude = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (34563379572452577643021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34128459600802577643020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082F04AtanShifted.lo = N3.frac (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee05dd55802649e3
  have hBridge24 : q11EdgeS001G009082F04AtanShifted.hi = N3.frac (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03d68222cbb88ac5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1945425331591774954509723181888593399580242984354526558878118281647919636013712482450378199780788671553754896161251953977329647329354174653707278005612610555641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F04AtanShifted.hi) = N3.frac (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1945425331451155791060734595086051692446853006439836687155960995052361707883829034694675857744973633528373702259482739908700724946664997386885450279552401830151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F04AtanShifted.lo) = N3.frac (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082F04AtanPositive.lo = N3.frac (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f3bb87b76b9e90e
  have hBridge46 : q11EdgeS001G009082F04AtanPositive.hi = N3.frac (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4ab8e6485820e7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F04AtanShifted.hi) = q11EdgeS001G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F04AtanShifted.lo) = q11EdgeS001G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082F04AtanValue_exact : atanI q11EdgeS001G009082F04AtanArgument = q11EdgeS001G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082F04AtanArgument q11EdgeS001G009082F04AtanMagnitude q11EdgeS001G009082F04AtanPositive q11EdgeS001G009082F04AtanValue
    q11EdgeS001G009082F04AtanMagnitude_exact q11EdgeS001G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04AtanArgument = N3.frac (34563379572452577643021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (34563379572452577643021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34563379572452577643021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F04AtanPositive.lo = N3.frac (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f3bb87b76b9e90e
  have hBridge10 : q11EdgeS001G009082F04AtanPositive.hi = N3.frac (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4ab8e6485820e7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713274116286 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2007677173114021185569393306101513960241883537535706068055986300193194054153530552115514750335992900855449212060678508177653554930418873942593508290905913280112748749737951232 rfl
  have hInt13 : (4595168552227595621756050726650949232562105683110433800978837473451285217564584059112679246947723047698424940086631700692475804347413754312177375222337128184248875273333499307 : Int) * 1099511627776 < ((1713274116286 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 941320425539613025125489291770470115990089281744491000789510893324612883027440754378823275840414154321784601669840359794550271491769276659150162214362925119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G009082F04AtanPositive.lo) = N3.frac (1713274116286) 1099511627776 := root129_rdn_cert (1713274116286 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713274116288 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2007677189326405852791612655307617039944591883497005513707750886651683220714243931379886199891323077657027599380147452091419361008923327492055284635736204985878453218101428223 rfl
  have hInt17 : (4595168552230277719462312373175454847675588907629233454325889314602197424377353328370286407969455064837765015416140620697148993572596522473808525040751402386153810972051249749 : Int) * 1099511627776 ≤ (1713274116288 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 941320409327228357903269942564367036287380935783191555137746306866123716466727375114451826285083977520206214350371415880784465413264823109688385869532633414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G009082F04AtanPositive.hi) = N3.frac (1713274116288) 1099511627776 := root129_rup_cert (1713274116288 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082F04AtanValue.lo = N3.frac (856637058143) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G009082F04AtanValue.hi = N3.frac (26769908067) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713274116286 : Int) * 549755813888 = (856637058143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082F04AtanPositive.lo) = q11EdgeS001G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713274116288 : Int) * 17179869184 = (26769908067 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082F04AtanPositive.hi) = q11EdgeS001G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082F04 : EV := ⟨⟨((7222292032229 : Rat) / 1099511627776), ((3611146016229 : Rat) / 549755813888)⟩, ⟨((132765631357 : Rat) / 68719476736), ((2124250101745 : Rat) / 1099511627776)⟩, ⟨((856637058143 : Rat) / 549755813888), ((26769908067 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS001G009082F04AtU_exact : edge q11EdgeS001G009082F04U q11EdgeS001G009082Y = q11EdgeS001G009082F04 := by
  refine q11Edge082_exact q11EdgeS001G009082F04U q11EdgeS001G009082Y q11EdgeS001G009082F04LogArgument q11EdgeS001G009082F04AtanArgument q11EdgeS001G009082F04LogValue q11EdgeS001G009082F04AtanValue q11EdgeS001G009082F04
    q11EdgeS001G009082F04LogArgument_exact q11EdgeS001G009082F04AtanArgument_exact q11EdgeS001G009082F04LogValue_exact q11EdgeS001G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F04U = N3.frac (34563379572452577643021) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (34563379572452577643021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34563379572452577643021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082F04LogValue.lo = N3.frac (132765631357) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G009082F04LogValue.hi = N3.frac (2124250101745) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (132765631357 : Int) * (68719476736 : Int) = (132765631357 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) = N3.frac (132765631357) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124250101745 : Int) * (1099511627776 : Int) = (2124250101745 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) = N3.frac (2124250101745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082F04AtanValue.lo = N3.frac (856637058143) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G009082F04AtanValue.hi = N3.frac (26769908067) (17179869184) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((132765631357 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (64046154621 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (64046154621) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344093127805969133248152862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34563379572452577643021 : Int) * (64046154621 : Int) * (344093127805969133248152862720000 : Int) = (2213651552321610659914930707550041 : Int) * 5007214026496063645000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (2213651552321610659914930707550041) (344093127805969133248152862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (856637058143 : Int) * (4301164097574614165601910784 : Int) = (582138382877957752571796875 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.lo) = N3.frac (582138382877957752571796875) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344093127805969133248152862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344093127805969133248152862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2213651552321610659914930707550041 : Int) * 4301164097574614165601910784 + (582138382877957752571796875 : Int) * 344093127805969133248152862720000) * (344093127805969133248152862720000 : Int) = (2260222622951847280120674457550041 : Int) * 344093127805969133248152862720000 * 4301164097574614165601910784 := rfl
  have hBridge57 : ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.lo)) = N3.frac (2260222622951847280120674457550041) (344093127805969133248152862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124250101745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024738473969 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024738473969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34563379572452577643021 : Int) * (1024738473969 : Int) * (5505490044895506131970445803520000 : Int) = (35418424838286362084529826383020349 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (35418424838286362084529826383020349) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134411378049206692675059712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (26769908067 : Int) * (134411378049206692675059712 : Int) = (18191824464957416094609375 : Int) * 1001442805299212729 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.hi) = N3.frac (18191824464957416094609375) (134411378049206692675059712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134411378049206692675059712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35418424838286362084529826383020349 : Int) * 134411378049206692675059712 + (18191824464957416094609375 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (36163561968371017847765026383020349 : Int) * 5505490044895506131970445803520000 * 134411378049206692675059712 := rfl
  have hBridge77 : ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.hi)) = N3.frac (36163561968371017847765026383020349) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344093127805969133248152862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7222292032229 : Int) * 344093127805969133248152862720000 ≤ (2260222622951847280120674457550041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120061667993387877358540282658816 rfl
  have hInt80 : (2260222622951847280120674457550041 : Int) * 1099511627776 < ((7222292032229 : Int)+1) * 344093127805969133248152862720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224031459812581255889612580061183 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.lo))) = N3.frac (7222292032229) 1099511627776 := root129_rdn_cert (7222292032229 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7222292032458 : Int)-1) * 5505490044895506131970445803520000 < (36163561968371017847765026383020349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1719300843534833397462291472973823 rfl
  have hInt84 : (36163561968371017847765026383020349 : Int) * 1099511627776 ≤ (7222292032458 : Int) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3786189201360672734508154330546176 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.hi))) = N3.frac (7222292032458) 1099511627776 := root129_rup_cert (7222292032458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082F04.g.lo = N3.frac (7222292032229) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7222292032229 : Int) * 1099511627776 = (7222292032229 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.lo))) = q11EdgeS001G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082F04.g.hi = N3.frac (3611146016229) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7222292032458 : Int) * 549755813888 = (3611146016229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F04AtanValue.hi))) = q11EdgeS001G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082F04.l.lo = N3.frac (132765631357) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (132765631357 : Int) * 68719476736 = (132765631357 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.lo) = q11EdgeS001G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082F04.l.hi = N3.frac (2124250101745) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124250101745 : Int) * 1099511627776 = (2124250101745 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F04LogValue.hi) = q11EdgeS001G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082F04.a.lo = N3.frac (856637058143) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856637058143 : Int) * 549755813888 = (856637058143 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G009082F04AtanValue.lo = q11EdgeS001G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082F04.a.hi = N3.frac (26769908067) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26769908067 : Int) * 17179869184 = (26769908067 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS001G009082F04AtanValue.hi = q11EdgeS001G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082F04_exact : edge (q11EdgeS001G009082X + frequencyEdge 4) q11EdgeS001G009082Y = q11EdgeS001G009082F04 := by
  rw [q11EdgeS001G009082F04U_exact]
  exact q11EdgeS001G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
