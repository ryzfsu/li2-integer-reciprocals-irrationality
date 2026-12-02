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
def q11EdgeS001G009082F01U : Rat := ((19541737492964386708021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082F01LogArgument : Rat := ((382068659625670070646493407369271581505736441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082F01AtanArgument : Rat := ((19541737492964386708021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082F01U_exact : q11EdgeS001G009082X + frequencyEdge 1 = q11EdgeS001G009082F01U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 2 + (3 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (19541737492964386708021 : Int) * 5007214026496063645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G009082X + frequencyEdge 1) = N3.frac (19541737492964386708021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082F01U = N3.frac (19541737492964386708021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19541737492964386708021 : Int) * 5007214026496063645000 = (19541737492964386708021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X + frequencyEdge 1) = q11EdgeS001G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082F01LogArgument_exact : q11EdgeS001G009082F01U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082F01LogArgument := by
  have hBridge1 : q11EdgeS001G009082F01U = N3.frac (19541737492964386708021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19541737492964386708021 : Int) * (19541737492964386708021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (381879504243930033842770907369271581505736441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082F01U * q11EdgeS001G009082F01U) = N3.frac (381879504243930033842770907369271581505736441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01U ^ 2) = (q11EdgeS001G009082F01U * q11EdgeS001G009082F01U) := pow_two q11EdgeS001G009082F01U
  have hBridge8 : (q11EdgeS001G009082F01U ^ 2) = N3.frac (381879504243930033842770907369271581505736441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381879504243930033842770907369271581505736441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082F01U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082F01LogArgument = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 = (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082F01U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082F01AtanArgument_exact : q11EdgeS001G009082F01U / q11EdgeS001G009082Y = q11EdgeS001G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G009082F01U = N3.frac (19541737492964386708021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19541737492964386708021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (19541737492964386708021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082F01U / q11EdgeS001G009082Y) = N3.frac (19541737492964386708021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082F01AtanArgument = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19541737492964386708021 : Int) * 434919971650000000000 = (19541737492964386708021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082F01U / q11EdgeS001G009082Y) = q11EdgeS001G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082F01LogK : Int := 4
def q11EdgeS001G009082F01LogDown : Rat := ((261799587019 : Rat) / 274877906944)
def q11EdgeS001G009082F01LogUp : Rat := ((1047198348077 : Rat) / 1099511627776)
def q11EdgeS001G009082F01LogY : Rat := ((-13078319925 : Rat) / 536677493963)
theorem q11EdgeS001G009082F01LogK_exact : logRed q11EdgeS001G009082F01LogArgument = q11EdgeS001G009082F01LogK := by
  have hBridge1 : q11EdgeS001G009082F01LogArgument = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6404124612249510203890045039730394359713161 : Int) * 382068659625670070646493407369271581505736441 + (-97590800066623663022122810414663143073852433 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082F01LogArgument.num = (382068659625670070646493407369271581505736441 : Int) ∧ q11EdgeS001G009082F01LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (6404124612249510203890045039730394359713161) (-97590800066623663022122810414663143073852433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382068659625670070646493407369271581505736441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382068659625670070646493407369271581505736441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382068659625670070646493407369271581505736441 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (382068659625670070646493407369271581505736441 : Int) * 1 * (401155076914222757732983178878250976400000000 : Int) = (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082F01LogArgument / pow2z (4 : Int)) = N3.frac (382068659625670070646493407369271581505736441) (401155076914222757732983178878250976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401155076914222757732983178878250976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401155076914222757732983178878250976399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382068659625670070646493407369271581505736441 : Int) * 3 ≤ (4 : Int) * 401155076914222757732983178878250976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458414328779880818992452493405189161082790677 rfl
  have hBridge42 : (q11EdgeS001G009082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401155076914222757732983178878250976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401155076914222757732983178878250976399999999 rfl
  have hInt45 : (2 : Int) * 401155076914222757732983178878250976400000000 ≤ (382068659625670070646493407369271581505736441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343895825048564696473513864351312791717209323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382068659625670070646493407369271581505736441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G009082F01LogDown_exact : rdn (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK) = q11EdgeS001G009082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogArgument = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401155076914222757732983178878250976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382068659625670070646493407369271581505736441 : Int) * 1 * (401155076914222757732983178878250976400000000 : Int) = (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK) = N3.frac (382068659625670070646493407369271581505736441) (401155076914222757732983178878250976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401155076914222757732983178878250976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047198348076 : Int) * 401155076914222757732983178878250976400000000 ≤ (382068659625670070646493407369271581505736441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340194763785743382240833294576069919150985216 rfl
  have hInt18 : (382068659625670070646493407369271581505736441 : Int) * 1099511627776 < ((1047198348076 : Int)+1) * 401155076914222757732983178878250976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60960313128479375492149884302181057249014783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK)) = N3.frac (1047198348076) 1099511627776 := root129_rdn_cert (1047198348076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F01LogDown = N3.frac (261799587019) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047198348076 : Int) * 274877906944 = (261799587019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK)) = q11EdgeS001G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F01LogUp_exact : rup (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK) = q11EdgeS001G009082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogArgument = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401155076914222757732983178878250976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382068659625670070646493407369271581505736441 : Int) * 1 * (401155076914222757732983178878250976400000000 : Int) = (382068659625670070646493407369271581505736441 : Int) * 25072192307138922358311448679890686025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK) = N3.frac (382068659625670070646493407369271581505736441) (401155076914222757732983178878250976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401155076914222757732983178878250976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047198348077 : Int)-1) * 401155076914222757732983178878250976400000000 < (382068659625670070646493407369271581505736441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340194763785743382240833294576069919150985215 rfl
  have hInt18 : (382068659625670070646493407369271581505736441 : Int) * 1099511627776 ≤ (1047198348077 : Int) * 401155076914222757732983178878250976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60960313128479375492149884302181057249014784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK)) = N3.frac (1047198348077) 1099511627776 := root129_rup_cert (1047198348077 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F01LogUp = N3.frac (1047198348077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047198348077 : Int) * 1099511627776 = (1047198348077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082F01LogArgument / pow2z q11EdgeS001G009082F01LogK)) = q11EdgeS001G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F01LogY_exact : logCoordinate q11EdgeS001G009082F01LogDown = q11EdgeS001G009082F01LogY := by
  have hBridge1 : q11EdgeS001G009082F01LogDown = N3.frac (261799587019) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((261799587019 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-13078319925 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082F01LogDown - (1 : Rat)) = N3.frac (-13078319925) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((261799587019 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (536677493963 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082F01LogDown + (1 : Rat)) = N3.frac (536677493963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13078319925 : Int) * 274877906944 * (536677493963 : Int) = (-13078319925 : Int) * 274877906944 * (536677493963 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082F01LogDown - (1 : Rat)) / (q11EdgeS001G009082F01LogDown + (1 : Rat))) = N3.frac (-13078319925) (536677493963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082F01LogDown = ((q11EdgeS001G009082F01LogDown - (1 : Rat)) / (q11EdgeS001G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082F01LogDown = N3.frac (-13078319925) (536677493963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt23 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13078319925 : Int) * 536677493963 = (-13078319925 : Int) * 536677493963 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082F01LogDown = q11EdgeS001G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082F01LogH0 : Rat := ((13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068 : Rat) / 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943)
def q11EdgeS001G009082F01LogH1 : Rat := ((48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447 : Rat) / 144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341)
def q11EdgeS001G009082F01LogH2 : Rat := ((167325681894513307823073057584139475841758740180393785499247348448339488 : Rat) / 836273515927840290160585314676722263834876893038510445216424303911244315)
def q11EdgeS001G009082F01LogH3 : Rat := ((82995429602565092601074616541018667302440988661 : Rat) / 580699661163842892192773205329092784503040823127)
def q11EdgeS001G009082F01LogH4 : Rat := ((288162676350819162177244 : Rat) / 2592204592737653113008321)
def q11EdgeS001G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F01LogP1 : Rat := ((171042452060652005625 : Rat) / 288022732526405901445369)
def q11EdgeS001G009082F01LogP2 : Rat := ((29255520406920439525314250786335031640625 : Rat) / 82957094451977556027539029332727540643291546161)
def q11EdgeS001G009082F01LogP3 : Rat := ((5003935946710115733610306312054504173895535824701740478515625 : Rat) / 23893529026509722576016723276477778966710768372528869863326408683178409)
def q11EdgeS001G009082F01LogP4 : Rat := ((855885474279738279467487243804212851544029631772525877115164797762719879150390625 : Rat) / 6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921)
def q11EdgeS001G009082F01LogP5 : Rat := ((146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625 : Rat) / 1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849)
def q11EdgeS001G009082F01LogP6 : Rat := ((25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625 : Rat) / 570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281)
theorem q11EdgeS001G009082F01LogH6_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 6 0 = q11EdgeS001G009082F01LogH6 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082F01LogH5_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 5 1 = q11EdgeS001G009082F01LogH5 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288022732526405901445369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH6)) = q11EdgeS001G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 5 0 q11EdgeS001G009082F01LogH6 q11EdgeS001G009082F01LogH5 q11EdgeS001G009082F01LogH6_exact hBridge32
theorem q11EdgeS001G009082F01LogH4_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 4 2 = q11EdgeS001G009082F01LogH4 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH4 = N3.frac (288162676350819162177244) (2592204592737653113008321) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (1 : Int) * (288022732526405901445369 : Int) = (15549313823695636875 : Int) * 288022732526405901445369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH5) = N3.frac (15549313823695636875) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2592204592737653113008321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288022732526405901445369 + (15549313823695636875 : Int) * 9) * (2592204592737653113008321 : Int) = (288162676350819162177244 : Int) * 9 * 288022732526405901445369 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH5)) = N3.frac (288162676350819162177244) (2592204592737653113008321) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2592204592737653113008321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2592204592737653113008321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288162676350819162177244 : Int) * 2592204592737653113008321 = (288162676350819162177244 : Int) * 2592204592737653113008321 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH5)) = q11EdgeS001G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 4 1 q11EdgeS001G009082F01LogH5 q11EdgeS001G009082F01LogH4 q11EdgeS001G009082F01LogH5_exact hBridge32
theorem q11EdgeS001G009082F01LogH3_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 3 3 = q11EdgeS001G009082F01LogH3 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH3 = N3.frac (82995429602565092601074616541018667302440988661) (580699661163842892192773205329092784503040823127) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH4 = N3.frac (288162676350819162177244) (2592204592737653113008321) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2592204592737653113008321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (288162676350819162177244 : Int) * (82957094451977556027539029332727540643291546161 : Int) = (5476450083933796219369601184446665592777500 : Int) * 288022732526405901445369 * 2592204592737653113008321 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH4) = N3.frac (5476450083933796219369601184446665592777500) (82957094451977556027539029332727540643291546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (580699661163842892192773205329092784503040823127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82957094451977556027539029332727540643291546161 + (5476450083933796219369601184446665592777500 : Int) * 7) * (580699661163842892192773205329092784503040823127 : Int) = (82995429602565092601074616541018667302440988661 : Int) * 7 * 82957094451977556027539029332727540643291546161 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH4)) = N3.frac (82995429602565092601074616541018667302440988661) (580699661163842892192773205329092784503040823127) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580699661163842892192773205329092784503040823127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580699661163842892192773205329092784503040823127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82995429602565092601074616541018667302440988661 : Int) * 580699661163842892192773205329092784503040823127 = (82995429602565092601074616541018667302440988661 : Int) * 580699661163842892192773205329092784503040823127 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH4)) = q11EdgeS001G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 3 2 q11EdgeS001G009082F01LogH4 q11EdgeS001G009082F01LogH3 q11EdgeS001G009082F01LogH4_exact hBridge32
theorem q11EdgeS001G009082F01LogH2_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 2 4 = q11EdgeS001G009082F01LogH2 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH2 = N3.frac (167325681894513307823073057584139475841758740180393785499247348448339488) (836273515927840290160585314676722263834876893038510445216424303911244315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH3 = N3.frac (82995429602565092601074616541018667302440988661) (580699661163842892192773205329092784503040823127) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (580699661163842892192773205329092784503040823127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167254703185568058032117062935344452766975378607702089043284860782248863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (82995429602565092601074616541018667302440988661 : Int) * (167254703185568058032117062935344452766975378607702089043284860782248863 : Int) = (14195741789049958191198929759004614956672314538339291192497533218125 : Int) * 288022732526405901445369 * 580699661163842892192773205329092784503040823127 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH3) = N3.frac (14195741789049958191198929759004614956672314538339291192497533218125) (167254703185568058032117062935344452766975378607702089043284860782248863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167254703185568058032117062935344452766975378607702089043284860782248863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (836273515927840290160585314676722263834876893038510445216424303911244315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167254703185568058032117062935344452766975378607702089043284860782248863 + (14195741789049958191198929759004614956672314538339291192497533218125 : Int) * 5) * (836273515927840290160585314676722263834876893038510445216424303911244315 : Int) = (167325681894513307823073057584139475841758740180393785499247348448339488 : Int) * 5 * 167254703185568058032117062935344452766975378607702089043284860782248863 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH3)) = N3.frac (167325681894513307823073057584139475841758740180393785499247348448339488) (836273515927840290160585314676722263834876893038510445216424303911244315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (836273515927840290160585314676722263834876893038510445216424303911244315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (836273515927840290160585314676722263834876893038510445216424303911244315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167325681894513307823073057584139475841758740180393785499247348448339488 : Int) * 836273515927840290160585314676722263834876893038510445216424303911244315 = (167325681894513307823073057584139475841758740180393785499247348448339488 : Int) * 836273515927840290160585314676722263834876893038510445216424303911244315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH3)) = q11EdgeS001G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 2 3 q11EdgeS001G009082F01LogH3 q11EdgeS001G009082F01LogH2 q11EdgeS001G009082F01LogH3_exact hBridge32
theorem q11EdgeS001G009082F01LogH1_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 1 5 = q11EdgeS001G009082F01LogH1 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH1 = N3.frac (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447) (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH2 = N3.frac (167325681894513307823073057584139475841758740180393785499247348448339488) (836273515927840290160585314676722263834876893038510445216424303911244315) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (836273515927840290160585314676722263834876893038510445216424303911244315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (167325681894513307823073057584139475841758740180393785499247348448339488 : Int) * (48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447 : Int) = (5723958984791639943232435949410159170269671062484875623333493605183554993459919529617124000 : Int) * 288022732526405901445369 * 836273515927840290160585314676722263834876893038510445216424303911244315 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH2) = N3.frac (5723958984791639943232435949410159170269671062484875623333493605183554993459919529617124000) (48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447 + (5723958984791639943232435949410159170269671062484875623333493605183554993459919529617124000 : Int) * 3) * (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 : Int) = (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447 : Int) * 3 * 48173156639400277847721483898723978536648853529927752733532772974289241460011728695469956865447 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH2)) = N3.frac (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447) (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447 : Int) * 144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 = (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447 : Int) * 144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH2)) = q11EdgeS001G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 1 4 q11EdgeS001G009082F01LogH2 q11EdgeS001G009082F01LogH1 q11EdgeS001G009082F01LogH2_exact hBridge32
theorem q11EdgeS001G009082F01LogH0_exact : hsum (q11EdgeS001G009082F01LogY ^ 2) 0 6 = q11EdgeS001G009082F01LogH0 := by
  have hBridge1 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt2 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge6 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge8 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F01LogH0 = N3.frac (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068) (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F01LogH1 = N3.frac (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447) (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341) := rfl
  have hInt19 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (171042452060652005625 : Int) * (48190328516354652767551181206572209014159662543115207360402773455104792124992108454058808237447 : Int) * (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) = (2747530651681887329071693457740288401618261102987489447541621147069275326624519082520541659388972663780810593213125 : Int) * 288022732526405901445369 * 144519469918200833543164451696171935609946560589783258200598318922867724380035186086409870596341 := rfl
  have hBridge23 : ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH1) = N3.frac (2747530651681887329071693457740288401618261102987489447541621147069275326624519082520541659388972663780810593213125) (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 + (2747530651681887329071693457740288401618261102987489447541621147069275326624519082520541659388972663780810593213125 : Int) * 1) * (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) = (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068 : Int) * 1 * 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH1)) = N3.frac (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068) (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068 : Int) * 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 = (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068 : Int) * 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F01LogY ^ 2) * q11EdgeS001G009082F01LogH1)) = q11EdgeS001G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 0 5 q11EdgeS001G009082F01LogH1 q11EdgeS001G009082F01LogH0 q11EdgeS001G009082F01LogH1_exact hBridge32
theorem q11EdgeS001G009082F01LogP0_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F01LogP0 := by
  have hBridge1 : q11EdgeS001G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082F01LogP1_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F01LogP1 := by
  have hBridge1 : q11EdgeS001G009082F01LogP1 = N3.frac (171042452060652005625) (288022732526405901445369) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (171042452060652005625 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 1 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP0 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171042452060652005625 : Int) * 288022732526405901445369 = (171042452060652005625 : Int) * 288022732526405901445369 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP0 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 0 q11EdgeS001G009082F01LogP0 q11EdgeS001G009082F01LogP1 q11EdgeS001G009082F01LogP0_exact hBridge19
theorem q11EdgeS001G009082F01LogP2_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F01LogP2 := by
  have hBridge1 : q11EdgeS001G009082F01LogP2 = N3.frac (29255520406920439525314250786335031640625) (82957094451977556027539029332727540643291546161) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP1 = N3.frac (171042452060652005625) (288022732526405901445369) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171042452060652005625 : Int) * (171042452060652005625 : Int) * (82957094451977556027539029332727540643291546161 : Int) = (29255520406920439525314250786335031640625 : Int) * 288022732526405901445369 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP1 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (29255520406920439525314250786335031640625) (82957094451977556027539029332727540643291546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29255520406920439525314250786335031640625 : Int) * 82957094451977556027539029332727540643291546161 = (29255520406920439525314250786335031640625 : Int) * 82957094451977556027539029332727540643291546161 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP1 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 1 q11EdgeS001G009082F01LogP1 q11EdgeS001G009082F01LogP2 q11EdgeS001G009082F01LogP1_exact hBridge19
theorem q11EdgeS001G009082F01LogP3_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F01LogP3 := by
  have hBridge1 : q11EdgeS001G009082F01LogP3 = N3.frac (5003935946710115733610306312054504173895535824701740478515625) (23893529026509722576016723276477778966710768372528869863326408683178409) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP2 = N3.frac (29255520406920439525314250786335031640625) (82957094451977556027539029332727540643291546161) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (82957094451977556027539029332727540643291546161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23893529026509722576016723276477778966710768372528869863326408683178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29255520406920439525314250786335031640625 : Int) * (171042452060652005625 : Int) * (23893529026509722576016723276477778966710768372528869863326408683178409 : Int) = (5003935946710115733610306312054504173895535824701740478515625 : Int) * 82957094451977556027539029332727540643291546161 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP2 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (5003935946710115733610306312054504173895535824701740478515625) (23893529026509722576016723276477778966710768372528869863326408683178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23893529026509722576016723276477778966710768372528869863326408683178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23893529026509722576016723276477778966710768372528869863326408683178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5003935946710115733610306312054504173895535824701740478515625 : Int) * 23893529026509722576016723276477778966710768372528869863326408683178409 = (5003935946710115733610306312054504173895535824701740478515625 : Int) * 23893529026509722576016723276477778966710768372528869863326408683178409 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP2 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 2 q11EdgeS001G009082F01LogP2 q11EdgeS001G009082F01LogP3 q11EdgeS001G009082F01LogP2_exact hBridge19
theorem q11EdgeS001G009082F01LogP4_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F01LogP4 := by
  have hBridge1 : q11EdgeS001G009082F01LogP4 = N3.frac (855885474279738279467487243804212851544029631772525877115164797762719879150390625) (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP3 = N3.frac (5003935946710115733610306312054504173895535824701740478515625) (23893529026509722576016723276477778966710768372528869863326408683178409) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (23893529026509722576016723276477778966710768372528869863326408683178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5003935946710115733610306312054504173895535824701740478515625 : Int) * (171042452060652005625 : Int) * (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 : Int) = (855885474279738279467487243804212851544029631772525877115164797762719879150390625 : Int) * 23893529026509722576016723276477778966710768372528869863326408683178409 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP3 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (855885474279738279467487243804212851544029631772525877115164797762719879150390625) (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855885474279738279467487243804212851544029631772525877115164797762719879150390625 : Int) * 6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 = (855885474279738279467487243804212851544029631772525877115164797762719879150390625 : Int) * 6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP3 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 3 q11EdgeS001G009082F01LogP3 q11EdgeS001G009082F01LogP4 q11EdgeS001G009082F01LogP3_exact hBridge19
theorem q11EdgeS001G009082F01LogP5_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F01LogP5 := by
  have hBridge1 : q11EdgeS001G009082F01LogP5 = N3.frac (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625) (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP4 = N3.frac (855885474279738279467487243804212851544029631772525877115164797762719879150390625) (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (855885474279738279467487243804212851544029631772525877115164797762719879150390625 : Int) * (171042452060652005625 : Int) * (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 : Int) = (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625 : Int) * 6881879519914325406817354842674854076664121932846821819076110424898463065715961242209993837921 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP4 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625) (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625 : Int) * 1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 = (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625 : Int) * 1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP4 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 4 q11EdgeS001G009082F01LogP4 q11EdgeS001G009082F01LogP5 q11EdgeS001G009082F01LogP4_exact hBridge19
theorem q11EdgeS001G009082F01LogP6_exact : (q11EdgeS001G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F01LogP6 := by
  have hBridge1 : q11EdgeS001G009082F01LogP6 = N3.frac (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625) (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281) := rfl
  have hBridge2 : q11EdgeS001G009082F01LogP5 = N3.frac (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625) (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849) := rfl
  have hBridge3 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hInt4 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge8 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge10 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge9.trans hBridge8
  have hInt11 : (1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146392750203900539838750751408784232373831678449575707416662391612666756405732962783341312408447265625 : Int) * (171042452060652005625 : Int) * (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 : Int) = (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625 : Int) * 1982137744243234401927469675288246069365946164676819423551427096280211237322883200437472527802654600109074717422037849 * 288022732526405901445369 := rfl
  have hBridge15 : (q11EdgeS001G009082F01LogP5 * (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625) (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625 : Int) * 570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 = (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625 : Int) * 570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 := rfl
  have hBridge19 : (q11EdgeS001G009082F01LogP5 * (q11EdgeS001G009082F01LogY ^ 2)) = q11EdgeS001G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01LogY ^ 2) 5 q11EdgeS001G009082F01LogP5 q11EdgeS001G009082F01LogP6 q11EdgeS001G009082F01LogP5_exact hBridge19
def q11EdgeS001G009082F01LogPositive : QI := ⟨((374361852879 : Rat) / 137438953472), ((1497447411517 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F01LogPositive_exact : logPos q11EdgeS001G009082F01LogArgument q11EdgeS001G009082F01LogK = q11EdgeS001G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082F01LogArgument q11EdgeS001G009082F01LogK q11EdgeS001G009082F01LogDown q11EdgeS001G009082F01LogUp q11EdgeS001G009082F01LogY q11EdgeS001G009082F01LogH0 q11EdgeS001G009082F01LogP6 q11EdgeS001G009082F01LogPositive
    q11EdgeS001G009082F01LogDown_exact q11EdgeS001G009082F01LogUp_exact q11EdgeS001G009082F01LogY_exact q11EdgeS001G009082F01LogH0_exact q11EdgeS001G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01LogDown = N3.frac (261799587019) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G009082F01LogUp = N3.frac (1047198348077) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082F01LogY = N3.frac (-13078319925) (536677493963) := rfl
  have hBridge7 : q11EdgeS001G009082F01LogH0 = N3.frac (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068) (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943) := rfl
  have hBridge8 : q11EdgeS001G009082F01LogP6 = N3.frac (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625) (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (261799587019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261799587018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (536677493963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536677493962 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13078319925 : Int) * 1 < (0 : Int) * 536677493963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13078319924 rfl
  have hBridge16 : q11EdgeS001G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082F01LogY) = N3.frac (13078319925) (536677493963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13078319925) (536677493963))
  have hInt18 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13078319925 : Int) * (13877711740354322700821359420475462773963241413840723454307531295108547936586806922144828236277971173427303832547478068 : Int) * (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) = (-181497153967282365138031798774390697770319231400218304328885013614379177516880873462014630858216798236009938252234545925224904900 : Int) * 536677493963 * 13874964209702640813492287727017722485561623152737735964859989673961478661260182403062307694618582200763523021954264943 := rfl
  have hBridge22 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0) = N3.frac (-181497153967282365138031798774390697770319231400218304328885013614379177516880873462014630858216798236009938252234545925224904900) (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-181497153967282365138031798774390697770319231400218304328885013614379177516880873462014630858216798236009938252234545925224904900 : Int) * (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) = (-362994307934564730276063597548781395540638462800436608657770027228758355033761746924029261716433596472019876504469091850449809800 : Int) * 1 * 7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) = N3.frac (-362994307934564730276063597548781395540638462800436608657770027228758355033761746924029261716433596472019876504469091850449809800) (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306389572724195776856113945365543850172544657660703447792352825120658419045556396179528610072075850037901504941690223168323298780075565468014662870276603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13078319925 : Int) * (25039374958777662206969808577041356611576508853639933420307378202713517869340689742458463268221978761687338352203369140625 : Int) * (306389572724195776856113945365543850172544657660703447792352825120658419045556396179528610072075850037901504941690223168323298780075565468014662870276603 : Int) = (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 536677493963 * 570900729340662651006785955240364393809363170782879680643584754654293468411711064803402990231973023032123845301175989773230196982482523771281 := rfl
  have hBridge32 : ((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) = N3.frac (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125) (306389572724195776856113945365543850172544657660703447792352825120658419045556396179528610072075850037901504941690223168323298780075565468014662870276603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (536677493963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13078319925 : Int) * (-13078319925 : Int) * (288022732526405901445369 : Int) = (171042452060652005625 : Int) * 536677493963 * 536677493963 := rfl
  have hBridge37 : (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) = N3.frac (171042452060652005625) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082F01LogY ^ 2) = (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogY) := pow_two q11EdgeS001G009082F01LogY
  have hBridge39 : (q11EdgeS001G009082F01LogY ^ 2) = N3.frac (171042452060652005625) (288022732526405901445369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 288022732526405901445369 - (171042452060652005625 : Int) * 1) * (288022732526405901445369 : Int) = (287851690074345249439744 : Int) * 1 * 288022732526405901445369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2)) = N3.frac (287851690074345249439744) (288022732526405901445369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (306389572724195776856113945365543850172544657660703447792352825120658419045556396179528610072075850037901504941690223168323298780075565468014662870276603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (288022732526405901445369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (306207623114368513086145018418958653018768149619881254290941215920399666973248042803541090312912486121193265169604719390215533723333396549348865739849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (287851690074345249439744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 288022732526405901445369 * (306207623114368513086145018418958653018768149619881254290941215920399666973248042803541090312912486121193265169604719390215533723333396549348865739849728 : Int) = (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 306389572724195776856113945365543850172544657660703447792352825120658419045556396179528610072075850037901504941690223168323298780075565468014662870276603 * (287851690074345249439744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))) = N3.frac (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125) (306207623114368513086145018418958653018768149619881254290941215920399666973248042803541090312912486121193265169604719390215533723333396549348865739849728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (306207623114368513086145018418958653018768149619881254290941215920399666973248042803541090312912486121193265169604719390215533723333396549348865739849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * (153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 : Int) = (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 1 * 306207623114368513086145018418958653018768149619881254290941215920399666973248042803541090312912486121193265169604719390215533723333396549348865739849728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2)))) = N3.frac (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125) (153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G009082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047198348077 : Int) * 274877906944 - (261799587019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047198348076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (261799587019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1047198348076 : Int) = (1 : Int) * 1099511627776 * (261799587019 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) / q11EdgeS001G009082F01LogDown) = N3.frac (1) (1047198348076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-362994307934564730276063597548781395540638462800436608657770027228758355033761746924029261716433596472019876504469091850449809800 : Int) * 153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 - (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109) * (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) = (-52244262513165884698773077009663296571528578217023587440308456356935873147560140002277741804840181576006116446175644539424875322100556031121683131517475 : Int) * 7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 * 153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) = N3.frac (-52244262513165884698773077009663296571528578217023587440308456356935873147560140002277741804840181576006116446175644539424875322100556031121683131517475) (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52244262513165884698773077009663296571528578217023587440308456356935873147560140002277741804840181576006116446175644539424875322100556031121683131517475 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) * (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Int) = (1391989253174996547536973443300532241106508150573754556880827059201888051505362348486797001622251026452653842381532931935289368595483499776536422657959371342483812336257 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogK : Rat) * L2.lo)) = N3.frac (1391989253174996547536973443300532241106508150573754556880827059201888051505362348486797001622251026452653842381532931935289368595483499776536422657959371342483812336257) (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-362994307934564730276063597548781395540638462800436608657770027228758355033761746924029261716433596472019876504469091850449809800 : Int) * 153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 + (327472956432927953286332721386555871722211541402498050026479383973058889817441889272037638645668124161902343791837990283966064453125 : Int) * 7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109) * (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) = (-52244262513165884694188455619602305225519920117611805236197494777300900447189428626654917347395995126197589505136290801158242509014824167146158229173725 : Int) * 7446381020889530081208164655563612751239007364217887320203435088387703802523014863591750470491512596637884880605471540408985039109 * 153103811557184256543072509209479326509384074809940627145470607960199833486624021401770545156456243060596632584802359695107766861666698274674432869924864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) = N3.frac (-52244262513165884694188455619602305225519920117611805236197494777300900447189428626654917347395995126197589505136290801158242509014824167146158229173725) (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047198348076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52244262513165884694188455619602305225519920117611805236197494777300900447189428626654917347395995126197589505136290801158242509014824167146158229173725 : Int) * 1047198348076 + (1 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) * (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) = (-52244262512142461879523635634719191901877397838758041392715287204229321766501938796243039231349644106480672396396074637420214830783933504505312277837277 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 * 1047198348076 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) / q11EdgeS001G009082F01LogDown)) = N3.frac (-52244262512142461879523635634719191901877397838758041392715287204229321766501938796243039231349644106480672396396074637420214830783933504505312277837277) (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52244262512142461879523635634719191901877397838758041392715287204229321766501938796243039231349644106480672396396074637420214830783933504505312277837277 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048) * (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Int) = (1391989253175484553567788733798572089363981719793406240301893306783076677289822119752265741089450356815343346677912185660198848787520647583695554817100370922719715179903 : Int) * 1071726680900289795801507564466355285565688523669584390018294255721398834406368149812393816095193701424176428093616517865754368031666887922721030089474048 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) / q11EdgeS001G009082F01LogDown)) + ((q11EdgeS001G009082F01LogK : Rat) * L2.hi)) = N3.frac (1391989253175484553567788733798572089363981719793406240301893306783076677289822119752265741089450356815343346677912185660198848787520647583695554817100370922719715179903) (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994894823032 : Int) * 511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 ≤ (1391989253174996547536973443300532241106508150573754556880827059201888051505362348486797001622251026452653842381532931935289368595483499776536422657959371342483812336257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291054227489723778461184916587994861995972870366838982264754680972150827232638634809382245452525591560481963312244716615089366932560604116379516080022884768043533074432 rfl
  have hInt115 : (1391989253174996547536973443300532241106508150573754556880827059201888051505362348486797001622251026452653842381532931935289368595483499776536422657959371342483812336257 : Int) * 1099511627776 < ((2994894823032 : Int)+1) * 511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219984877401237771203077647339825003023676884953511850683116649156232253443615709087671385421723724380459097752292578662389026637226844729827640143977115231956466925567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogK : Rat) * L2.lo))) = N3.frac (2994894823032) 1099511627776 := root129_rdn_cert (2994894823032 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994894823034 : Int)-1) * 511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 < (1391989253175484553567788733798572089363981719793406240301893306783076677289822119752265741089450356815343346677912185660198848787520647583695554817100370922719715179903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316583427904987100687021647546976246972155641081670436841812004011655775440549442135519301516193601802039708359041305538404432272619501830802286220933138462244211785727 rfl
  have hInt119 : (1391989253175484553567788733798572089363981719793406240301893306783076677289822119752265741089450356815343346677912185660198848787520647583695554817100370922719715179903 : Int) * 1099511627776 ≤ (2994894823034 : Int) * 511039104890961549664262563927819865019649755320350832947871330128383080676254343897053630874249315940941061064537295277478393569787448846207156224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194455676985974448977240916380843618047494114238680396106059326116727305235704901761534329358055714138901352705495989739073961297167947015404870003066861537755788214272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) / q11EdgeS001G009082F01LogDown)) + ((q11EdgeS001G009082F01LogK : Rat) * L2.hi))) = N3.frac (2994894823034) 1099511627776 := root129_rup_cert (2994894823034 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082F01LogPositive.lo = N3.frac (374361852879) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G009082F01LogPositive.hi = N3.frac (1497447411517) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994894823032 : Int) * 137438953472 = (374361852879 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogK : Rat) * L2.lo))) = q11EdgeS001G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994894823034 : Int) * 549755813888 = (1497447411517 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082F01LogY * q11EdgeS001G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082F01LogY) * q11EdgeS001G009082F01LogP6) / ((1 : Rat) - (q11EdgeS001G009082F01LogY ^ 2))))) + ((q11EdgeS001G009082F01LogUp - q11EdgeS001G009082F01LogDown) / q11EdgeS001G009082F01LogDown)) + ((q11EdgeS001G009082F01LogK : Rat) * L2.hi))) = q11EdgeS001G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082F01LogValue : QI := ⟨((374361852879 : Rat) / 137438953472), ((1497447411517 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F01LogValue_exact : logI q11EdgeS001G009082F01LogArgument = q11EdgeS001G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082F01LogArgument q11EdgeS001G009082F01LogK q11EdgeS001G009082F01LogPositive q11EdgeS001G009082F01LogValue q11EdgeS001G009082F01LogK_exact q11EdgeS001G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01LogArgument = N3.frac (382068659625670070646493407369271581505736441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (382068659625670070646493407369271581505736441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382068659625670070646493407369271581505736440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F01LogPositive.lo = N3.frac (374361852879) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G009082F01LogPositive.hi = N3.frac (1497447411517) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082F01LogValue.lo = N3.frac (374361852879) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G009082F01LogValue.hi = N3.frac (1497447411517) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374361852879 : Int) * 137438953472 = (374361852879 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G009082F01LogPositive.lo = q11EdgeS001G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497447411517 : Int) * 549755813888 = (1497447411517 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082F01LogPositive.hi = q11EdgeS001G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082F01AtanMagnitude : Rat := ((19541737492964386708021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082F01AtanReduced : Rat := ((434919971650000000000 : Rat) / 19541737492964386708021)
def q11EdgeS001G009082F01AtanRatio : Rat := ((434919971650000000000 : Rat) / 19541737492964386708021)
def q11EdgeS001G009082F01AtanDown : Rat := ((24470678011 : Rat) / 1099511627776)
def q11EdgeS001G009082F01AtanUp : Rat := ((6117669503 : Rat) / 274877906944)
def q11EdgeS001G009082F01AtanIndex : Nat := 0
theorem q11EdgeS001G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082F01AtanArgument = q11EdgeS001G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082F01AtanArgument = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (19541737492964386708021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19541737492964386708021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082F01AtanMagnitude = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19541737492964386708021 : Int) * 434919971650000000000 = (19541737492964386708021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082F01AtanArgument = q11EdgeS001G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082F01AtanMagnitude = q11EdgeS001G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G009082F01AtanMagnitude = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (19541737492964386708021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19106817521314386708020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (19541737492964386708021 : Int) = (434919971650000000000 : Int) * 1 * (19541737492964386708021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082F01AtanMagnitude) = N3.frac (434919971650000000000) (19541737492964386708021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082F01AtanReduced = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hInt14 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 19541737492964386708021 = (434919971650000000000 : Int) * 19541737492964386708021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082F01AtanMagnitude) = q11EdgeS001G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082F01AtanIndex_exact : atIdx q11EdgeS001G009082F01AtanReduced = q11EdgeS001G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G009082F01AtanReduced = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19541737492964386708021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19541737492964386708020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 19541737492964386708021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16062377719764386708020 rfl
  have hBridge13 : q11EdgeS001G009082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082F01AtanIndex]
theorem q11EdgeS001G009082F01AtanRatio_exact : (q11EdgeS001G009082F01AtanReduced - (q11EdgeS001G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082F01AtanReduced * ((q11EdgeS001G009082F01AtanIndex : Rat) / 4)) = q11EdgeS001G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G009082F01AtanReduced = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 19541737492964386708021) * (19541737492964386708021 : Int) = (434919971650000000000 : Int) * 19541737492964386708021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082F01AtanReduced - ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (19541737492964386708021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19541737492964386708021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082F01AtanReduced * ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082F01AtanReduced * ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (19541737492964386708021 : Int) = (434919971650000000000 : Int) * 19541737492964386708021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F01AtanReduced - ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F01AtanReduced * ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (19541737492964386708021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082F01AtanRatio = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hInt35 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19541737492964386708021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 19541737492964386708021 = (434919971650000000000 : Int) * 19541737492964386708021 := rfl
  have hBridge38 : ((q11EdgeS001G009082F01AtanReduced - ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F01AtanReduced * ((q11EdgeS001G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082F01AtanDown_exact : rdn q11EdgeS001G009082F01AtanRatio = q11EdgeS001G009082F01AtanDown := by
  have hBridge1 : q11EdgeS001G009082F01AtanRatio = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hInt2 : 0 < (19541737492964386708021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24470678011 : Int) * 19541737492964386708021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15365387528329837973769 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((24470678011 : Int)+1) * 19541737492964386708021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4176349964634548734251 rfl
  have hBridge5 : (rdn q11EdgeS001G009082F01AtanRatio) = N3.frac (24470678011) 1099511627776 := root129_rdn_cert (24470678011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24470678011 : Int) * 1099511627776 = (24470678011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082F01AtanRatio) = q11EdgeS001G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082F01AtanUp_exact : rup q11EdgeS001G009082F01AtanRatio = q11EdgeS001G009082F01AtanUp := by
  have hBridge1 : q11EdgeS001G009082F01AtanRatio = N3.frac (434919971650000000000) (19541737492964386708021) := rfl
  have hInt2 : 0 < (19541737492964386708021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24470678012 : Int)-1) * 19541737492964386708021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15365387528329837973768 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (24470678012 : Int) * 19541737492964386708021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4176349964634548734252 rfl
  have hBridge5 : (rup q11EdgeS001G009082F01AtanRatio) = N3.frac (24470678012) 1099511627776 := root129_rup_cert (24470678012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F01AtanUp = N3.frac (6117669503) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24470678012 : Int) * 274877906944 = (6117669503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082F01AtanRatio) = q11EdgeS001G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082F01AtanH0 : Rat := ((8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082F01AtanH1 : Rat := ((2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082F01AtanH2 : Rat := ((1223991974677119530924524494316892502237305964215955587238445869189142579693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082F01AtanH3 : Rat := ((144632942707187355367087345171319693335223444939215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082F01AtanH4 : Rat := ((13292794689020058571522847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F01AtanP1 : Rat := ((598814082318038916121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082F01AtanP2 : Rat := ((358578305182395087295691984011420473686641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082F01AtanP3 : Rat := ((214721738756953612284993748734874484094331315215449704637239561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082F01AtanP4 : Rat := ((128578400947478867518900498727407607579070703838932332910909770390715259473861862881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082F01AtanP5 : Rat := ((76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082F01AtanP6 : Rat := ((46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082F01AtanH6_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 6 0 = q11EdgeS001G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082F01AtanH5_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 5 1 = q11EdgeS001G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-598814082318038916121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH6)) = q11EdgeS001G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 5 0 q11EdgeS001G009082F01AtanH6 q11EdgeS001G009082F01AtanH5 q11EdgeS001G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_571ab4ff29963382 : q11EdgeS001G009082F01AtanH4 = N3.frac (13292794689020058571522847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanH4_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 4 2 = q11EdgeS001G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH4 = N3.frac (13292794689020058571522847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_571ab4ff29963382
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-598814082318038916121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-598814082318038916121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH5) = N3.frac (-598814082318038916121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-598814082318038916121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292794689020058571522847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH5)) = N3.frac (13292794689020058571522847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292794689020058571522847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292794689020058571522847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH5)) = q11EdgeS001G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 4 1 q11EdgeS001G009082F01AtanH5 q11EdgeS001G009082F01AtanH4 q11EdgeS001G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21b29653a336f1f7 : q11EdgeS001G009082F01AtanH3 = N3.frac (144632942707187355367087345171319693335223444939215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanH3_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 3 3 = q11EdgeS001G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH3 = N3.frac (144632942707187355367087345171319693335223444939215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b29653a336f1f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH4 = N3.frac (13292794689020058571522847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_571ab4ff29963382
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-598814082318038916121 : Int) * (13292794689020058571522847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7959912653147647868207609656046515816268116487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH4) = N3.frac (-7959912653147647868207609656046515816268116487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7959912653147647868207609656046515816268116487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144632942707187355367087345171319693335223444939215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH4)) = N3.frac (144632942707187355367087345171319693335223444939215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144632942707187355367087345171319693335223444939215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144632942707187355367087345171319693335223444939215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH4)) = q11EdgeS001G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 3 2 q11EdgeS001G009082F01AtanH4 q11EdgeS001G009082F01AtanH3 q11EdgeS001G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e8660888987b850 : q11EdgeS001G009082F01AtanH2 = N3.frac (1223991974677119530924524494316892502237305964215955587238445869189142579693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanH2_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 2 4 = q11EdgeS001G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH2 = N3.frac (1223991974677119530924524494316892502237305964215955587238445869189142579693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e8660888987b850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH3 = N3.frac (144632942707187355367087345171319693335223444939215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b29653a336f1f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-598814082318038916121 : Int) * (144632942707187355367087345171319693335223444939215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-86608242860161895340134739590005846228075263769670147965445661328585015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH3) = N3.frac (-86608242860161895340134739590005846228075263769670147965445661328585015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-86608242860161895340134739590005846228075263769670147965445661328585015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223991974677119530924524494316892502237305964215955587238445869189142579693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH3)) = N3.frac (1223991974677119530924524494316892502237305964215955587238445869189142579693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223991974677119530924524494316892502237305964215955587238445869189142579693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223991974677119530924524494316892502237305964215955587238445869189142579693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH3)) = q11EdgeS001G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 2 3 q11EdgeS001G009082F01AtanH3 q11EdgeS001G009082F01AtanH2 q11EdgeS001G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d38868eb24cef2f3 : q11EdgeS001G009082F01AtanH1 = N3.frac (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanH1_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 1 5 = q11EdgeS001G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH1 = N3.frac (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d38868eb24cef2f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH2 = N3.frac (1223991974677119530924524494316892502237305964215955587238445869189142579693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e8660888987b850
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-598814082318038916121 : Int) * (1223991974677119530924524494316892502237305964215955587238445869189142579693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-732943631080923659281953320904479912049775432827526651115252204804777882043420292012891584930853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH2) = N3.frac (-732943631080923659281953320904479912049775432827526651115252204804777882043420292012891584930853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-732943631080923659281953320904479912049775432827526651115252204804777882043420292012891584930853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH2)) = N3.frac (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH2)) = q11EdgeS001G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 1 4 q11EdgeS001G009082F01AtanH2 q11EdgeS001G009082F01AtanH1 q11EdgeS001G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65437a1a33bcd1f6 : q11EdgeS001G009082F01AtanH0 = N3.frac (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanH0_exact : hsum (-q11EdgeS001G009082F01AtanDown ^ 2) 0 6 = q11EdgeS001G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge8 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (-598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F01AtanH0 = N3.frac (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65437a1a33bcd1f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F01AtanH1 = N3.frac (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d38868eb24cef2f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-598814082318038916121 : Int) * (2466332082857570221506968117304928212454073947889106422637717804829859005394596414984508318826814427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1476874382887893431368701767434940924893150610605938792149543848433166695005950076892387928891547546814148972674285677667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH1) = N3.frac (-1476874382887893431368701767434940924893150610605938792149543848433166695005950076892387928891547546814148972674285677667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1476874382887893431368701767434940924893150610605938792149543848433166695005950076892387928891547546814148972674285677667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH1)) = N3.frac (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F01AtanDown ^ 2)) * q11EdgeS001G009082F01AtanH1)) = q11EdgeS001G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F01AtanDown ^ 2) 0 5 q11EdgeS001G009082F01AtanH1 q11EdgeS001G009082F01AtanH0 q11EdgeS001G009082F01AtanH1_exact hBridge33
theorem q11EdgeS001G009082F01AtanP0_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d75662aad5fdd0d4 : q11EdgeS001G009082F01AtanP1 = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP1_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP1 = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d75662aad5fdd0d4
  have hBridge2 : q11EdgeS001G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP0 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598814082318038916121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (598814082318038916121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP0 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 0 q11EdgeS001G009082F01AtanP0 q11EdgeS001G009082F01AtanP1 q11EdgeS001G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30ff74100bbf3cd6 : q11EdgeS001G009082F01AtanP2 = N3.frac (358578305182395087295691984011420473686641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP2_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP2 = N3.frac (358578305182395087295691984011420473686641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30ff74100bbf3cd6
  have hBridge2 : q11EdgeS001G009082F01AtanP1 = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d75662aad5fdd0d4
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598814082318038916121 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (358578305182395087295691984011420473686641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP1 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (358578305182395087295691984011420473686641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358578305182395087295691984011420473686641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (358578305182395087295691984011420473686641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP1 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 1 q11EdgeS001G009082F01AtanP1 q11EdgeS001G009082F01AtanP2 q11EdgeS001G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8143029dca3b5916 : q11EdgeS001G009082F01AtanP3 = N3.frac (214721738756953612284993748734874484094331315215449704637239561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP3_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP3 = N3.frac (214721738756953612284993748734874484094331315215449704637239561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8143029dca3b5916
  have hBridge2 : q11EdgeS001G009082F01AtanP2 = N3.frac (358578305182395087295691984011420473686641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30ff74100bbf3cd6
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358578305182395087295691984011420473686641 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (214721738756953612284993748734874484094331315215449704637239561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP2 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (214721738756953612284993748734874484094331315215449704637239561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214721738756953612284993748734874484094331315215449704637239561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (214721738756953612284993748734874484094331315215449704637239561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP2 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 2 q11EdgeS001G009082F01AtanP2 q11EdgeS001G009082F01AtanP3 q11EdgeS001G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c72b54d651f3e26 : q11EdgeS001G009082F01AtanP4 = N3.frac (128578400947478867518900498727407607579070703838932332910909770390715259473861862881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP4_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP4 = N3.frac (128578400947478867518900498727407607579070703838932332910909770390715259473861862881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c72b54d651f3e26
  have hBridge2 : q11EdgeS001G009082F01AtanP3 = N3.frac (214721738756953612284993748734874484094331315215449704637239561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8143029dca3b5916
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214721738756953612284993748734874484094331315215449704637239561 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (128578400947478867518900498727407607579070703838932332910909770390715259473861862881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP3 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (128578400947478867518900498727407607579070703838932332910909770390715259473861862881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128578400947478867518900498727407607579070703838932332910909770390715259473861862881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (128578400947478867518900498727407607579070703838932332910909770390715259473861862881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP3 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 3 q11EdgeS001G009082F01AtanP3 q11EdgeS001G009082F01AtanP4 q11EdgeS001G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_962de48738721892 : q11EdgeS001G009082F01AtanP5 = N3.frac (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP5_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP5 = N3.frac (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_962de48738721892
  have hBridge2 : q11EdgeS001G009082F01AtanP4 = N3.frac (128578400947478867518900498727407607579070703838932332910909770390715259473861862881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c72b54d651f3e26
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128578400947478867518900498727407607579070703838932332910909770390715259473861862881 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP4 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP4 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 4 q11EdgeS001G009082F01AtanP4 q11EdgeS001G009082F01AtanP5 q11EdgeS001G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01ee77c888ed4af8 : q11EdgeS001G009082F01AtanP6 = N3.frac (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanP6_exact : (q11EdgeS001G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G009082F01AtanP6 = N3.frac (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01ee77c888ed4af8
  have hBridge2 : q11EdgeS001G009082F01AtanP5 = N3.frac (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_962de48738721892
  have hBridge3 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24470678011 : Int) * (24470678011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (598814082318038916121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F01AtanDown ^ 2) = (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanDown) := pow_two q11EdgeS001G009082F01AtanDown
  have hBridge10 : (q11EdgeS001G009082F01AtanDown ^ 2) = N3.frac (598814082318038916121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76994557169285423541637558268058421869188521283021492245523454862194619656324454220898193842751162404601 : Int) * (598814082318038916121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F01AtanP5 * (q11EdgeS001G009082F01AtanDown ^ 2)) = N3.frac (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F01AtanP5 * (q11EdgeS001G009082F01AtanDown ^ 2)) = q11EdgeS001G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F01AtanDown ^ 2) 5 q11EdgeS001G009082F01AtanP5 q11EdgeS001G009082F01AtanP6 q11EdgeS001G009082F01AtanP5_exact hBridge19
def q11EdgeS001G009082F01AtanSeries : QI := ⟨((264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Rat) / (3465 * 2 ^ 520)), ((264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G009082F01AtanShifted : QI := ⟨((264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Rat) / (3465 * 2 ^ 520)), ((264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G009082F01AtanPositive : QI := ⟨((351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Rat) / (66089630126953125 * 2 ^ 520)), ((351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G009082F01AtanValue : QI := ⟨((851321093649 : Rat) / 549755813888), ((425660546825 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_35c6d42f12019c5e : q11EdgeS001G009082F01AtanSeries.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ef8f3569cffe156 : q11EdgeS001G009082F01AtanSeries.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanSeries_exact : atser q11EdgeS001G009082F01AtanRatio = q11EdgeS001G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082F01AtanRatio q11EdgeS001G009082F01AtanDown q11EdgeS001G009082F01AtanUp q11EdgeS001G009082F01AtanH0 q11EdgeS001G009082F01AtanP6 q11EdgeS001G009082F01AtanSeries
    q11EdgeS001G009082F01AtanDown_exact q11EdgeS001G009082F01AtanUp_exact q11EdgeS001G009082F01AtanH0_exact q11EdgeS001G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01AtanDown = N3.frac (24470678011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F01AtanUp = N3.frac (6117669503) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G009082F01AtanH0 = N3.frac (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65437a1a33bcd1f6
  have hBridge7 : q11EdgeS001G009082F01AtanP6 = N3.frac (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01ee77c888ed4af8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24470678011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24470678011 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24470678011 : Int) * (8946018953188250369726391229223001203627537421542653533166085126564910843593348789314828761186786038378590341912895778870173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (218915149283772956666026221939330556169034913415423449512638778517586115744495220444539851922603855373112772773024870413333060854865903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) = N3.frac (218915149283772956666026221939330556169034913415423449512638778517586115744495220444539851922603855373112772773024870413333060854865903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24470678011 : Int) * (46105425094809435003402789246275739958965130923412457219940141906487793673496727803293448104526434746579195995154146103472721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1128231012055360831373102344984907013456602071603285341975467421287310470885941290536505313911804656321341888908677825609731244513037931 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) = N3.frac (1128231012055360831373102344984907013456602071603285341975467421287310470885941290536505313911804656321341888908677825609731244513037931) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1128231012055360831373102344984907013456602071603285341975467421287310470885941290536505313911804656321341888908677825609731244513037931 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (86787000927335448567161718844992847188969390123329641690420570868254651606610868502808101070138819717026299146821371200748557270233687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat)) = N3.frac (86787000927335448567161718844992847188969390123329641690420570868254651606610868502808101070138819717026299146821371200748557270233687) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((218915149283772956666026221939330556169034913415423449512638778517586115744495220444539851922603855373112772773024870413333060854865903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (86787000927335448567161718844992847188969390123329641690420570868254651606610868502808101070138819717026299146821371200748557270233687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) - ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat))) = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((218915149283772956666026221939330556169034913415423449512638778517586115744495220444539851922603855373112772773024870413333060854865903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (86787000927335448567161718844992847188969390123329641690420570868254651606610868502808101070138819717026299146821371200748557270233687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (264652176273944122582792665211489320357160401651496009192289397757543682971570087247901772192249595918775833502686489092424286249656886639784002174841265642383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) + ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat))) = N3.frac (264652176273944122582792665211489320357160401651496009192289397757543682971570087247901772192249595918775833502686489092424286249656886639784002174841265642383) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6117669503 : Int) * 1099511627776 - (24470678011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082F01AtanUp - q11EdgeS001G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((264652176273944122582792665211489320357160401651496009192289397757543682971570087247901772192249595918775833502686489092424286249656886639784002174841265642383 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) + ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F01AtanUp - q11EdgeS001G009082F01AtanDown)) = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082F01AtanSeries.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35c6d42f12019c5e
  have hBridge52 : q11EdgeS001G009082F01AtanSeries.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ef8f3569cffe156
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) - ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat))) = q11EdgeS001G009082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanH0) + ((q11EdgeS001G009082F01AtanDown * q11EdgeS001G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F01AtanUp - q11EdgeS001G009082F01AtanDown)) = q11EdgeS001G009082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1e4a0f30da49231 : q11EdgeS001G009082F01AtanShifted.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac423d7bbb680610 : q11EdgeS001G009082F01AtanShifted.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanShifted_exact : atanS q11EdgeS001G009082F01AtanReduced = q11EdgeS001G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082F01AtanReduced q11EdgeS001G009082F01AtanRatio q11EdgeS001G009082F01AtanIndex q11EdgeS001G009082F01AtanSeries q11EdgeS001G009082F01AtanShifted
    q11EdgeS001G009082F01AtanIndex_exact q11EdgeS001G009082F01AtanRatio_exact q11EdgeS001G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01AtanSeries.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35c6d42f12019c5e
  have hBridge5 : q11EdgeS001G009082F01AtanSeries.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ef8f3569cffe156
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082F01AtanSeries.lo) = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082F01AtanSeries.hi) = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082F01AtanShifted.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1e4a0f30da49231
  have hBridge17 : q11EdgeS001G009082F01AtanShifted.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac423d7bbb680610
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082F01AtanSeries.lo) = q11EdgeS001G009082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082F01AtanSeries.hi) = q11EdgeS001G009082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7a94739e5ff95b4e : q11EdgeS001G009082F01AtanPositive.lo = N3.frac (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bbe9cc77ce200ec : q11EdgeS001G009082F01AtanPositive.hi = N3.frac (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F01AtanPositive_exact : atanP q11EdgeS001G009082F01AtanMagnitude = q11EdgeS001G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082F01AtanMagnitude q11EdgeS001G009082F01AtanReduced q11EdgeS001G009082F01AtanShifted q11EdgeS001G009082F01AtanPositive
    q11EdgeS001G009082F01AtanReduced_exact q11EdgeS001G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01AtanMagnitude = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (19541737492964386708021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19106817521314386708020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082F01AtanShifted.lo = N3.frac (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1e4a0f30da49231
  have hBridge24 : q11EdgeS001G009082F01AtanShifted.hi = N3.frac (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac423d7bbb680610
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (264652176284760981309637578293226554758393722900914901756623522795270661836672000322912260065966456565890833182755289408759960197989613875512736083427561102223 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F01AtanShifted.hi) = N3.frac (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (264652176273944122582191231295062885698589970939900208761269839883989008554655472691784767456615782600051373362270427071785293996569414537362814672958546191473 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F01AtanShifted.lo) = N3.frac (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082F01AtanPositive.lo = N3.frac (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a94739e5ff95b4e
  have hBridge46 : q11EdgeS001G009082F01AtanPositive.hi = N3.frac (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bbe9cc77ce200ec
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F01AtanShifted.hi) = q11EdgeS001G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F01AtanShifted.lo) = q11EdgeS001G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082F01AtanValue_exact : atanI q11EdgeS001G009082F01AtanArgument = q11EdgeS001G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082F01AtanArgument q11EdgeS001G009082F01AtanMagnitude q11EdgeS001G009082F01AtanPositive q11EdgeS001G009082F01AtanValue
    q11EdgeS001G009082F01AtanMagnitude_exact q11EdgeS001G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01AtanArgument = N3.frac (19541737492964386708021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (19541737492964386708021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19541737492964386708021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F01AtanPositive.lo = N3.frac (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a94739e5ff95b4e
  have hBridge10 : q11EdgeS001G009082F01AtanPositive.hi = N3.frac (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bbe9cc77ce200ec
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1702642187298 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205161754733708795962922840078765098557138724758351157615877961790484834066859933224303518585869261987673313259167349825636371320247322092703914757261372332316365288441380864 rfl
  have hInt13 : (351280975387162498373483609421823846834436931647231680797872230255995740812429341824838721233215342095255273031967499514255707983934219707128564216874816809981550703680401389 : Int) * 1099511627776 < ((1702642187298 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21684214393493835628991205911387522691474569032433232295314130018577238023984013429107098812315896102883133950872563095302384558382535645891752204682384467683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G009082F01AtanPositive.lo) = N3.frac (1702642187298) 1099511627776 := root129_rdn_cert (1702642187298 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1702642187300 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205161755993420683217312180364749331964538456692166477145578578113827456250760197739879184928203730499610111848196465068717346393768635562770423250202615940452188709084725247 rfl
  have hInt17 : (351280975387368813581669046752623809368689755813206436308964419400106859823180991058586628117132823889943519429133078593301299252451692971267672696022090070818655930579963923 : Int) * 1099511627776 ≤ (1702642187300 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21684213133781948374601865625403289284074837098617912765613513695234615840083748913531432469981427590946335361843447852221409484861222175825243711741140859547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G009082F01AtanPositive.hi) = N3.frac (1702642187300) 1099511627776 := root129_rup_cert (1702642187300 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082F01AtanValue.lo = N3.frac (851321093649) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G009082F01AtanValue.hi = N3.frac (425660546825) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702642187298 : Int) * 549755813888 = (851321093649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082F01AtanPositive.lo) = q11EdgeS001G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702642187300 : Int) * 274877906944 = (425660546825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082F01AtanPositive.hi) = q11EdgeS001G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082F01 : EV := ⟨⟨((1700919847177 : Rat) / 1099511627776), ((850459923591 : Rat) / 549755813888)⟩, ⟨((374361852879 : Rat) / 274877906944), ((1497447411517 : Rat) / 1099511627776)⟩, ⟨((851321093649 : Rat) / 549755813888), ((425660546825 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G009082F01AtU_exact : edge q11EdgeS001G009082F01U q11EdgeS001G009082Y = q11EdgeS001G009082F01 := by
  refine q11Edge082_exact q11EdgeS001G009082F01U q11EdgeS001G009082Y q11EdgeS001G009082F01LogArgument q11EdgeS001G009082F01AtanArgument q11EdgeS001G009082F01LogValue q11EdgeS001G009082F01AtanValue q11EdgeS001G009082F01
    q11EdgeS001G009082F01LogArgument_exact q11EdgeS001G009082F01AtanArgument_exact q11EdgeS001G009082F01LogValue_exact q11EdgeS001G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F01U = N3.frac (19541737492964386708021) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (19541737492964386708021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19541737492964386708021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082F01LogValue.lo = N3.frac (374361852879) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G009082F01LogValue.hi = N3.frac (1497447411517) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374361852879 : Int) * (274877906944 : Int) = (374361852879 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) = N3.frac (374361852879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497447411517 : Int) * (1099511627776 : Int) = (1497447411517 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) = N3.frac (1497447411517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082F01AtanValue.lo = N3.frac (851321093649) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G009082F01AtanValue.hi = N3.frac (425660546825) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374361852879 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99483945935 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (99483945935) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19541737492964386708021 : Int) * (99483945935 : Int) * (275274502244775306598522290176000 : Int) = (388817831245206298028238758968927 : Int) * 5007214026496063645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (388817831245206298028238758968927) (275274502244775306598522290176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (851321093649 : Int) * (4301164097574614165601910784 : Int) = (578525852991984492266953125 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.lo) = N3.frac (578525852991984492266953125) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((388817831245206298028238758968927 : Int) * 4301164097574614165601910784 + (578525852991984492266953125 : Int) * 275274502244775306598522290176000) * (275274502244775306598522290176000 : Int) = (425843485836693305533323758968927 : Int) * 275274502244775306598522290176000 * 4301164097574614165601910784 := rfl
  have hBridge57 : ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.lo)) = N3.frac (425843485836693305533323758968927) (275274502244775306598522290176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497447411517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397935783741 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (397935783741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19541737492964386708021 : Int) * (397935783741 : Int) * (5505490044895506131970445803520000 : Int) = (7776356624923667698057739566086561 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (7776356624923667698057739566086561) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (425660546825 : Int) * (2150582048787307082800955392 : Int) = (289262926496332027361328125 : Int) * 1001442805299212729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.hi) = N3.frac (289262926496332027361328125) (2150582048787307082800955392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7776356624923667698057739566086561 : Int) * 2150582048787307082800955392 + (289262926496332027361328125 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (8516869716754277688102739566086561 : Int) * 5505490044895506131970445803520000 * 2150582048787307082800955392 := rfl
  have hBridge77 : ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.hi)) = N3.frac (8516869716754277688102739566086561) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275274502244775306598522290176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1700919847177 : Int) * 275274502244775306598522290176000 ≤ (425843485836693305533323758968927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200699729965060535350036740964352 rfl
  have hInt80 : (425843485836693305533323758968927 : Int) * 1099511627776 < ((1700919847177 : Int)+1) * 275274502244775306598522290176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74574772279714771248485549211647 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.lo))) = N3.frac (1700919847177) 1099511627776 := root129_rdn_cert (1700919847177 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1700919847182 : Int)-1) * 5505490044895506131970445803520000 < (8516869716754277688102739566086561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4434801152142114901153459350798335 rfl
  have hInt84 : (8516869716754277688102739566086561 : Int) * 1099511627776 ≤ (1700919847182 : Int) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070688892753391230816986452721664 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.hi))) = N3.frac (1700919847182) 1099511627776 := root129_rup_cert (1700919847182 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082F01.g.lo = N3.frac (1700919847177) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1700919847177 : Int) * 1099511627776 = (1700919847177 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.lo))) = q11EdgeS001G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082F01.g.hi = N3.frac (850459923591) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1700919847182 : Int) * 549755813888 = (850459923591 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F01AtanValue.hi))) = q11EdgeS001G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082F01.l.lo = N3.frac (374361852879) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374361852879 : Int) * 274877906944 = (374361852879 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.lo) = q11EdgeS001G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082F01.l.hi = N3.frac (1497447411517) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497447411517 : Int) * 1099511627776 = (1497447411517 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F01LogValue.hi) = q11EdgeS001G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082F01.a.lo = N3.frac (851321093649) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851321093649 : Int) * 549755813888 = (851321093649 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G009082F01AtanValue.lo = q11EdgeS001G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082F01.a.hi = N3.frac (425660546825) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425660546825 : Int) * 274877906944 = (425660546825 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G009082F01AtanValue.hi = q11EdgeS001G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082F01_exact : edge (q11EdgeS001G009082X + frequencyEdge 1) q11EdgeS001G009082Y = q11EdgeS001G009082F01 := by
  rw [q11EdgeS001G009082F01U_exact]
  exact q11EdgeS001G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
