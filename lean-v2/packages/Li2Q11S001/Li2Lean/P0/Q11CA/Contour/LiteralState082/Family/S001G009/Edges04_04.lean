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
def q11EdgeS001G009082P04U : Rat := ((8275505933348243506771 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082P04LogArgument : Rat := ((68673153834622019705668045884694163522846441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082P04AtanArgument : Rat := ((8275505933348243506771 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082P04U_exact : q11EdgeS001G009082X - pinnedEdge 4 = q11EdgeS001G009082P04U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (24 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (8275505933348243506771 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 4) = N3.frac (8275505933348243506771) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P04U = N3.frac (8275505933348243506771) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8275505933348243506771 : Int) * 5007214026496063645000 = (8275505933348243506771 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 4) = q11EdgeS001G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P04LogArgument_exact : q11EdgeS001G009082P04U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P04LogArgument := by
  have hBridge1 : q11EdgeS001G009082P04U = N3.frac (8275505933348243506771) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8275505933348243506771 : Int) * (8275505933348243506771 : Int) * (25072192307138922358311448679890686025000000 : Int) = (68483998452881982901945545884694163522846441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082P04U * q11EdgeS001G009082P04U) = N3.frac (68483998452881982901945545884694163522846441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04U ^ 2) = (q11EdgeS001G009082P04U * q11EdgeS001G009082P04U) := pow_two q11EdgeS001G009082P04U
  have hBridge8 : (q11EdgeS001G009082P04U ^ 2) = N3.frac (68483998452881982901945545884694163522846441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68483998452881982901945545884694163522846441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P04U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P04LogArgument = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 = (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P04U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P04AtanArgument_exact : q11EdgeS001G009082P04U / q11EdgeS001G009082Y = q11EdgeS001G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P04U = N3.frac (8275505933348243506771) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8275505933348243506771 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (8275505933348243506771 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P04U / q11EdgeS001G009082Y) = N3.frac (8275505933348243506771) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P04AtanArgument = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8275505933348243506771 : Int) * 434919971650000000000 = (8275505933348243506771 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P04U / q11EdgeS001G009082Y) = q11EdgeS001G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P04LogK : Int := 2
def q11EdgeS001G009082P04LogDown : Rat := ((752895181963 : Rat) / 1099511627776)
def q11EdgeS001G009082P04LogUp : Rat := ((188223795491 : Rat) / 274877906944)
def q11EdgeS001G009082P04LogY : Rat := ((-346616445813 : Rat) / 1852406809739)
theorem q11EdgeS001G009082P04LogK_exact : logRed q11EdgeS001G009082P04LogArgument = q11EdgeS001G009082P04LogK := by
  have hBridge1 : q11EdgeS001G009082P04LogArgument = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (791830121442962669426104209980417066403161 : Int) * 68673153834622019705668045884694163522846441 + (-2168835938820430155130176530418051350160816 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P04LogArgument.num = (68673153834622019705668045884694163522846441 : Int) ∧ q11EdgeS001G009082P04LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (791830121442962669426104209980417066403161) (-2168835938820430155130176530418051350160816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68673153834622019705668045884694163522846441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68673153834622019705668045884694163522846441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68673153834622019705668045884694163522846441 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68673153834622019705668045884694163522846441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P04LogArgument / pow2z (1 : Int)) = N3.frac (68673153834622019705668045884694163522846441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50144384614277844716622897359781372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50144384614277844716622897359781372049999999 rfl
  have hInt41 : (4 : Int) * 50144384614277844716622897359781372050000000 < (68673153834622019705668045884694163522846441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5441923046754680250512548214957002368539322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68673153834622019705668045884694163522846441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G009082P04LogDown_exact : rdn (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK) = q11EdgeS001G009082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogArgument = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68673153834622019705668045884694163522846441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK) = N3.frac (68673153834622019705668045884694163522846441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752895181963 : Int) * 100288769228555689433245794719562744100000000 ≤ (68673153834622019705668045884694163522846441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38162260749312587099400963966508240498345216 rfl
  have hInt18 : (68673153834622019705668045884694163522846441 : Int) * 1099511627776 < ((752895181963 : Int)+1) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62126508479243102333844830753054503601654783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK)) = N3.frac (752895181963) 1099511627776 := root129_rdn_cert (752895181963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P04LogDown = N3.frac (752895181963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752895181963 : Int) * 1099511627776 = (752895181963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK)) = q11EdgeS001G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P04LogUp_exact : rup (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK) = q11EdgeS001G009082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogArgument = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68673153834622019705668045884694163522846441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (68673153834622019705668045884694163522846441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK) = N3.frac (68673153834622019705668045884694163522846441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752895181964 : Int)-1) * 100288769228555689433245794719562744100000000 < (68673153834622019705668045884694163522846441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38162260749312587099400963966508240498345215 rfl
  have hInt18 : (68673153834622019705668045884694163522846441 : Int) * 1099511627776 ≤ (752895181964 : Int) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62126508479243102333844830753054503601654784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK)) = N3.frac (752895181964) 1099511627776 := root129_rup_cert (752895181964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P04LogUp = N3.frac (188223795491) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752895181964 : Int) * 274877906944 = (188223795491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P04LogArgument / pow2z q11EdgeS001G009082P04LogK)) = q11EdgeS001G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P04LogY_exact : logCoordinate q11EdgeS001G009082P04LogDown = q11EdgeS001G009082P04LogY := by
  have hBridge1 : q11EdgeS001G009082P04LogDown = N3.frac (752895181963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752895181963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346616445813 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P04LogDown - (1 : Rat)) = N3.frac (-346616445813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752895181963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852406809739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P04LogDown + (1 : Rat)) = N3.frac (1852406809739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346616445813 : Int) * 1099511627776 * (1852406809739 : Int) = (-346616445813 : Int) * 1099511627776 * (1852406809739 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P04LogDown - (1 : Rat)) / (q11EdgeS001G009082P04LogDown + (1 : Rat))) = N3.frac (-346616445813) (1852406809739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P04LogDown = ((q11EdgeS001G009082P04LogDown - (1 : Rat)) / (q11EdgeS001G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P04LogDown = N3.frac (-346616445813) (1852406809739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt23 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346616445813 : Int) * 1852406809739 = (-346616445813 : Int) * 1852406809739 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P04LogDown = q11EdgeS001G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P04LogH0 : Rat := ((16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212 : Rat) / 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035)
def q11EdgeS001G009082P04LogH1 : Rat := ((4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499 : Rat) / 14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505)
def q11EdgeS001G009082P04LogH2 : Rat := ((290095295721558988379885107419736338885028584390464379583455963292310443552 : Rat) / 1414119977000832062117917427244380999543183149225811764972064544196858644635)
def q11EdgeS001G009082P04LogH3 : Rat := ((12104413426546449253328930360445814120338220462325 : Rat) / 82422069616836608659658416058326508539118978214487)
def q11EdgeS001G009082P04LogH4 : Rat := ((3529709774637631316800732 : Rat) / 30882698898906777707233089)
def q11EdgeS001G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P04LogP1 : Rat := ((120142960508036365230969 : Rat) / 3431410988767419745248121)
def q11EdgeS001G009082P04LogP2 : Rat := ((14434330959635585671080347053574527428716678961 : Rat) / 11774581373833801237094059436903786934159854030641)
def q11EdgeS001G009082P04LogP3 : Rat := ((1734183254443424819131286949241539032787430661839337779901679387943209 : Rat) / 40403427914309487489083355064125171415519518549308907570630415548481675561)
def q11EdgeS001G009082P04LogP4 : Rat := ((208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521 : Rat) / 138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881)
def q11EdgeS001G009082P04LogP5 : Rat := ((25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849 : Rat) / 475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601)
def q11EdgeS001G009082P04LogP6 : Rat := ((3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681 : Rat) / 1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721)
theorem q11EdgeS001G009082P04LogH6_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 6 0 = q11EdgeS001G009082P04LogH6 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P04LogH5_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 5 1 = q11EdgeS001G009082P04LogH5 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3431410988767419745248121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH6)) = q11EdgeS001G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 5 0 q11EdgeS001G009082P04LogH6 q11EdgeS001G009082P04LogH5 q11EdgeS001G009082P04LogH6_exact hBridge32
theorem q11EdgeS001G009082P04LogH4_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 4 2 = q11EdgeS001G009082P04LogH4 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH4 = N3.frac (3529709774637631316800732) (30882698898906777707233089) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (1 : Int) * (3431410988767419745248121 : Int) = (10922087318912396839179 : Int) * 3431410988767419745248121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH5) = N3.frac (10922087318912396839179) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30882698898906777707233089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3431410988767419745248121 + (10922087318912396839179 : Int) * 9) * (30882698898906777707233089 : Int) = (3529709774637631316800732 : Int) * 9 * 3431410988767419745248121 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH5)) = N3.frac (3529709774637631316800732) (30882698898906777707233089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30882698898906777707233089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30882698898906777707233089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3529709774637631316800732 : Int) * 30882698898906777707233089 = (3529709774637631316800732 : Int) * 30882698898906777707233089 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH5)) = q11EdgeS001G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 4 1 q11EdgeS001G009082P04LogH5 q11EdgeS001G009082P04LogH4 q11EdgeS001G009082P04LogH5_exact hBridge32
theorem q11EdgeS001G009082P04LogH3_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 3 3 = q11EdgeS001G009082P04LogH3 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH3 = N3.frac (12104413426546449253328930360445814120338220462325) (82422069616836608659658416058326508539118978214487) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH4 = N3.frac (3529709774637631316800732) (30882698898906777707233089) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30882698898906777707233089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (3529709774637631316800732 : Int) * (11774581373833801237094059436903786934159854030641 : Int) = (47118864673235430890695846220289598025480918812 : Int) * 3431410988767419745248121 * 30882698898906777707233089 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH4) = N3.frac (47118864673235430890695846220289598025480918812) (11774581373833801237094059436903786934159854030641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82422069616836608659658416058326508539118978214487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11774581373833801237094059436903786934159854030641 + (47118864673235430890695846220289598025480918812 : Int) * 7) * (82422069616836608659658416058326508539118978214487 : Int) = (12104413426546449253328930360445814120338220462325 : Int) * 7 * 11774581373833801237094059436903786934159854030641 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH4)) = N3.frac (12104413426546449253328930360445814120338220462325) (82422069616836608659658416058326508539118978214487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82422069616836608659658416058326508539118978214487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82422069616836608659658416058326508539118978214487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12104413426546449253328930360445814120338220462325 : Int) * 82422069616836608659658416058326508539118978214487 = (12104413426546449253328930360445814120338220462325 : Int) * 82422069616836608659658416058326508539118978214487 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH4)) = q11EdgeS001G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 3 2 q11EdgeS001G009082P04LogH4 q11EdgeS001G009082P04LogH3 q11EdgeS001G009082P04LogH4_exact hBridge32
theorem q11EdgeS001G009082P04LogH2_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 2 4 = q11EdgeS001G009082P04LogH2 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH2 = N3.frac (290095295721558988379885107419736338885028584390464379583455963292310443552) (1414119977000832062117917427244380999543183149225811764972064544196858644635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH3 = N3.frac (12104413426546449253328930360445814120338220462325) (82422069616836608659658416058326508539118978214487) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82422069616836608659658416058326508539118978214487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282823995400166412423583485448876199908636629845162352994412908839371728927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (12104413426546449253328930360445814120338220462325 : Int) * (282823995400166412423583485448876199908636629845162352994412908839371728927 : Int) = (1454260064278515191260324394172027795278390909060405317808610890587742925 : Int) * 3431410988767419745248121 * 82422069616836608659658416058326508539118978214487 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH3) = N3.frac (1454260064278515191260324394172027795278390909060405317808610890587742925) (282823995400166412423583485448876199908636629845162352994412908839371728927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282823995400166412423583485448876199908636629845162352994412908839371728927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1414119977000832062117917427244380999543183149225811764972064544196858644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282823995400166412423583485448876199908636629845162352994412908839371728927 + (1454260064278515191260324394172027795278390909060405317808610890587742925 : Int) * 5) * (1414119977000832062117917427244380999543183149225811764972064544196858644635 : Int) = (290095295721558988379885107419736338885028584390464379583455963292310443552 : Int) * 5 * 282823995400166412423583485448876199908636629845162352994412908839371728927 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH3)) = N3.frac (290095295721558988379885107419736338885028584390464379583455963292310443552) (1414119977000832062117917427244380999543183149225811764972064544196858644635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1414119977000832062117917427244380999543183149225811764972064544196858644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1414119977000832062117917427244380999543183149225811764972064544196858644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290095295721558988379885107419736338885028584390464379583455963292310443552 : Int) * 1414119977000832062117917427244380999543183149225811764972064544196858644635 = (290095295721558988379885107419736338885028584390464379583455963292310443552 : Int) * 1414119977000832062117917427244380999543183149225811764972064544196858644635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH3)) = q11EdgeS001G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 2 3 q11EdgeS001G009082P04LogH3 q11EdgeS001G009082P04LogH2 q11EdgeS001G009082P04LogH3_exact hBridge32
theorem q11EdgeS001G009082P04LogH1_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 1 5 = q11EdgeS001G009082P04LogH1 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH1 = N3.frac (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499) (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH2 = N3.frac (290095295721558988379885107419736338885028584390464379583455963292310443552) (1414119977000832062117917427244380999543183149225811764972064544196858644635) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1414119977000832062117917427244380999543183149225811764972064544196858644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (290095295721558988379885107419736338885028584390464379583455963292310443552 : Int) * (4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835 : Int) = (34852907657442392287548902212431913251481496054467343728483397633229870943860264499357419316761888 : Int) * 3431410988767419745248121 * 1414119977000832062117917427244380999543183149225811764972064544196858644635 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH2) = N3.frac (34852907657442392287548902212431913251481496054467343728483397633229870943860264499357419316761888) (4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835 + (34852907657442392287548902212431913251481496054467343728483397633229870943860264499357419316761888 : Int) * 3) * (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 : Int) = (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499 : Int) * 3 * 4852426828516186015594377680234839327122600348067471970399639348264231733851054367017506081840480835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH2)) = N3.frac (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499) (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499 : Int) * 14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 = (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499 : Int) * 14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH2)) = q11EdgeS001G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 1 4 q11EdgeS001G009082P04LogH2 q11EdgeS001G009082P04LogH1 q11EdgeS001G009082P04LogH2_exact hBridge32
theorem q11EdgeS001G009082P04LogH0_exact : hsum (q11EdgeS001G009082P04LogY ^ 2) 0 6 = q11EdgeS001G009082P04LogH0 := by
  have hBridge1 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt2 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge6 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge8 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P04LogH0 = N3.frac (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212) (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P04LogH1 = N3.frac (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499) (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505) := rfl
  have hInt19 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120142960508036365230969 : Int) * (4956985551488513192457024386872135066877044836230874001585089541163921346682635160515578339790766499 : Int) * (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) = (198515639783797101007163720007721980075295269151402790246585015552725740587393661710685744315271991289285175426289894169177 : Int) * 3431410988767419745248121 * 14557280485548558046783133040704517981367801044202415911198918044792695201553163101052518245521442505 := rfl
  have hBridge23 : ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH1) = N3.frac (198515639783797101007163720007721980075295269151402790246585015552725740587393661710685744315271991289285175426289894169177) (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 + (198515639783797101007163720007721980075295269151402790246585015552725740587393661710685744315271991289285175426289894169177 : Int) * 1) * (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) = (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212 : Int) * 1 * 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH1)) = N3.frac (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212) (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212 : Int) * 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 = (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212 : Int) * 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P04LogY ^ 2) * q11EdgeS001G009082P04LogH1)) = q11EdgeS001G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 0 5 q11EdgeS001G009082P04LogH1 q11EdgeS001G009082P04LogH0 q11EdgeS001G009082P04LogH1_exact hBridge32
theorem q11EdgeS001G009082P04LogP0_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P04LogP0 := by
  have hBridge1 : q11EdgeS001G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P04LogP1_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P04LogP1 := by
  have hBridge1 : q11EdgeS001G009082P04LogP1 = N3.frac (120142960508036365230969) (3431410988767419745248121) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120142960508036365230969 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP0 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120142960508036365230969 : Int) * 3431410988767419745248121 = (120142960508036365230969 : Int) * 3431410988767419745248121 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP0 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 0 q11EdgeS001G009082P04LogP0 q11EdgeS001G009082P04LogP1 q11EdgeS001G009082P04LogP0_exact hBridge19
theorem q11EdgeS001G009082P04LogP2_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P04LogP2 := by
  have hBridge1 : q11EdgeS001G009082P04LogP2 = N3.frac (14434330959635585671080347053574527428716678961) (11774581373833801237094059436903786934159854030641) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP1 = N3.frac (120142960508036365230969) (3431410988767419745248121) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120142960508036365230969 : Int) * (120142960508036365230969 : Int) * (11774581373833801237094059436903786934159854030641 : Int) = (14434330959635585671080347053574527428716678961 : Int) * 3431410988767419745248121 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP1 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (14434330959635585671080347053574527428716678961) (11774581373833801237094059436903786934159854030641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14434330959635585671080347053574527428716678961 : Int) * 11774581373833801237094059436903786934159854030641 = (14434330959635585671080347053574527428716678961 : Int) * 11774581373833801237094059436903786934159854030641 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP1 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 1 q11EdgeS001G009082P04LogP1 q11EdgeS001G009082P04LogP2 q11EdgeS001G009082P04LogP1_exact hBridge19
theorem q11EdgeS001G009082P04LogP3_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P04LogP3 := by
  have hBridge1 : q11EdgeS001G009082P04LogP3 = N3.frac (1734183254443424819131286949241539032787430661839337779901679387943209) (40403427914309487489083355064125171415519518549308907570630415548481675561) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP2 = N3.frac (14434330959635585671080347053574527428716678961) (11774581373833801237094059436903786934159854030641) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (11774581373833801237094059436903786934159854030641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40403427914309487489083355064125171415519518549308907570630415548481675561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14434330959635585671080347053574527428716678961 : Int) * (120142960508036365230969 : Int) * (40403427914309487489083355064125171415519518549308907570630415548481675561 : Int) = (1734183254443424819131286949241539032787430661839337779901679387943209 : Int) * 11774581373833801237094059436903786934159854030641 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP2 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (1734183254443424819131286949241539032787430661839337779901679387943209) (40403427914309487489083355064125171415519518549308907570630415548481675561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40403427914309487489083355064125171415519518549308907570630415548481675561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40403427914309487489083355064125171415519518549308907570630415548481675561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1734183254443424819131286949241539032787430661839337779901679387943209 : Int) * 40403427914309487489083355064125171415519518549308907570630415548481675561 = (1734183254443424819131286949241539032787430661839337779901679387943209 : Int) * 40403427914309487489083355064125171415519518549308907570630415548481675561 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP2 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 2 q11EdgeS001G009082P04LogP2 q11EdgeS001G009082P04LogP3 q11EdgeS001G009082P04LogP2_exact hBridge19
theorem q11EdgeS001G009082P04LogP4_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P04LogP4 := by
  have hBridge1 : q11EdgeS001G009082P04LogP4 = N3.frac (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521) (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP3 = N3.frac (1734183254443424819131286949241539032787430661839337779901679387943209) (40403427914309487489083355064125171415519518549308907570630415548481675561) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (40403427914309487489083355064125171415519518549308907570630415548481675561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1734183254443424819131286949241539032787430661839337779901679387943209 : Int) * (120142960508036365230969 : Int) * (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 : Int) = (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521 : Int) * 40403427914309487489083355064125171415519518549308907570630415548481675561 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP3 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521) (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521 : Int) * 138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 = (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521 : Int) * 138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP3 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 3 q11EdgeS001G009082P04LogP3 q11EdgeS001G009082P04LogP4 q11EdgeS001G009082P04LogP3_exact hBridge19
theorem q11EdgeS001G009082P04LogP5_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P04LogP5 := by
  have hBridge1 : q11EdgeS001G009082P04LogP5 = N3.frac (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849) (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP4 = N3.frac (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521) (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208349910252294367539747658049033120869164183110448205311497722881274702490843713349140039521 : Int) * (120142960508036365230969 : Int) * (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 : Int) = (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849 : Int) * 138640766529033886159839362292423980774931438516213484868561124236120906681458696200500173766870881 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP4 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849) (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849 : Int) * 475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 = (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849 : Int) * 475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP4 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 4 q11EdgeS001G009082P04LogP4 q11EdgeS001G009082P04LogP5 q11EdgeS001G009082P04LogP4_exact hBridge19
theorem q11EdgeS001G009082P04LogP6_exact : (q11EdgeS001G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P04LogP6 := by
  have hBridge1 : q11EdgeS001G009082P04LogP6 = N3.frac (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681) (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721) := rfl
  have hBridge2 : q11EdgeS001G009082P04LogP5 = N3.frac (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849) (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601) := rfl
  have hBridge3 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hInt4 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge8 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge10 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge9.trans hBridge8
  have hInt11 : (475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25031775039294323208327435107008235268040913007774197382467540416280178701340780595227020475176685342742706953125849 : Int) * (120142960508036365230969 : Int) * (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 : Int) = (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681 : Int) * 475733449758865159723929317730229886305080622240722685604204871832932328240549466711794531712480616825232472560155114864601 * 3431410988767419745248121 := rfl
  have hBridge15 : (q11EdgeS001G009082P04LogP5 * (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681) (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681 : Int) * 1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 = (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681 : Int) * 1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 := rfl
  have hBridge19 : (q11EdgeS001G009082P04LogP5 * (q11EdgeS001G009082P04LogY ^ 2)) = q11EdgeS001G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04LogY ^ 2) 5 q11EdgeS001G009082P04LogP5 q11EdgeS001G009082P04LogP6 q11EdgeS001G009082P04LogP5_exact hBridge19
def q11EdgeS001G009082P04LogPositive : QI := ⟨((1107866808431 : Rat) / 1099511627776), ((1107866810005 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P04LogPositive_exact : logPos q11EdgeS001G009082P04LogArgument q11EdgeS001G009082P04LogK = q11EdgeS001G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P04LogArgument q11EdgeS001G009082P04LogK q11EdgeS001G009082P04LogDown q11EdgeS001G009082P04LogUp q11EdgeS001G009082P04LogY q11EdgeS001G009082P04LogH0 q11EdgeS001G009082P04LogP6 q11EdgeS001G009082P04LogPositive
    q11EdgeS001G009082P04LogDown_exact q11EdgeS001G009082P04LogUp_exact q11EdgeS001G009082P04LogY_exact q11EdgeS001G009082P04LogH0_exact q11EdgeS001G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04LogDown = N3.frac (752895181963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P04LogUp = N3.frac (188223795491) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G009082P04LogY = N3.frac (-346616445813) (1852406809739) := rfl
  have hBridge7 : q11EdgeS001G009082P04LogH0 = N3.frac (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212) (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035) := rfl
  have hBridge8 : q11EdgeS001G009082P04LogP6 = N3.frac (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681) (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752895181963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752895181962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852406809739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852406809738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346616445813 : Int) * 1 < (0 : Int) * 1852406809739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346616445812 rfl
  have hBridge16 : q11EdgeS001G009082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P04LogY) = N3.frac (346616445813) (1852406809739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346616445813) (1852406809739))
  have hInt18 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346616445813 : Int) * (16849186381344077691344689840565768000753117047576696786393755529705357229006624996623494354252093580172421715031718914430212 : Int) * (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) = (-5840205098342287059210438825227756133495772138312214664622582399243686065823782664960158738803332220573639382585276326679846761468102356 : Int) * 1852406809739 * 16650670741560280590337526120558046020677821778425293996147170514152631488419231334912808609936821588883136539605429020261035 := rfl
  have hBridge22 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0) = N3.frac (-5840205098342287059210438825227756133495772138312214664622582399243686065823782664960158738803332220573639382585276326679846761468102356) (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5840205098342287059210438825227756133495772138312214664622582399243686065823782664960158738803332220573639382585276326679846761468102356 : Int) * (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) = (-11680410196684574118420877650455512266991544276624429329245164798487372131647565329920317477606664441147278765170552653359693522936204712 : Int) * 1 * 30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) = N3.frac (-11680410196684574118420877650455512266991544276624429329245164798487372131647565329920317477606664441147278765170552653359693522936204712) (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3023937391608747027576462690399551021447909175416438674197463885880919849283440729101071298485010683992068432526362766557923872659502364488029342320808272517819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346616445813 : Int) * (3007391559991988307687538879908464528120857919727386292528864025005455417316751500808543506199984085354048978167988559027261995755409217681 : Int) * (3023937391608747027576462690399551021447909175416438674197463885880919849283440729101071298485010683992068432526362766557923872659502364488029342320808272517819 : Int) = (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 1852406809739 * 1632436987226803102307024179047195541339662431766859337387457657283740118529631674177069757935745167560303841281819768915921245369724056202064664721 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) = N3.frac (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653) (3023937391608747027576462690399551021447909175416438674197463885880919849283440729101071298485010683992068432526362766557923872659502364488029342320808272517819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852406809739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346616445813 : Int) * (-346616445813 : Int) * (3431410988767419745248121 : Int) = (120142960508036365230969 : Int) * 1852406809739 * 1852406809739 := rfl
  have hBridge37 : (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) = N3.frac (120142960508036365230969) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P04LogY ^ 2) = (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogY) := pow_two q11EdgeS001G009082P04LogY
  have hBridge39 : (q11EdgeS001G009082P04LogY ^ 2) = N3.frac (120142960508036365230969) (3431410988767419745248121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3431410988767419745248121 - (120142960508036365230969 : Int) * 1) * (3431410988767419745248121 : Int) = (3311268028259383380017152 : Int) * 1 * 3431410988767419745248121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2)) = N3.frac (3311268028259383380017152) (3431410988767419745248121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3023937391608747027576462690399551021447909175416438674197463885880919849283440729101071298485010683992068432526362766557923872659502364488029342320808272517819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3431410988767419745248121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2918061181557521098251026071870918980250479207761245929896902081361008238838924743738742173275788849916589470052141546297761375235023232577603810551487034032128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3311268028259383380017152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 3431410988767419745248121 * (2918061181557521098251026071870918980250479207761245929896902081361008238838924743738742173275788849916589470052141546297761375235023232577603810551487034032128 : Int) = (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 3023937391608747027576462690399551021447909175416438674197463885880919849283440729101071298485010683992068432526362766557923872659502364488029342320808272517819 * (3311268028259383380017152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))) = N3.frac (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653) (2918061181557521098251026071870918980250479207761245929896902081361008238838924743738742173275788849916589470052141546297761375235023232577603810551487034032128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2918061181557521098251026071870918980250479207761245929896902081361008238838924743738742173275788849916589470052141546297761375235023232577603810551487034032128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * (1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 : Int) = (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 1 * 2918061181557521098251026071870918980250479207761245929896902081361008238838924743738742173275788849916589470052141546297761375235023232577603810551487034032128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2)))) = N3.frac (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653) (1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G009082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G009082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188223795491 : Int) * 1099511627776 - (752895181963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752895181963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752895181963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752895181963 : Int) = (1 : Int) * 1099511627776 * (752895181963 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) / q11EdgeS001G009082P04LogDown) = N3.frac (1) (752895181963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11680410196684574118420877650455512266991544276624429329245164798487372131647565329920317477606664441147278765170552653359693522936204712 : Int) * 1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 - (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865) * (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) = (-19338484457102661157198374406821338067045137590118860101673551314998600745764536303228880906329743127772171480669979319929563071071666997633953079506791202297967 : Int) * 30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 * 1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) = N3.frac (-19338484457102661157198374406821338067045137590118860101673551314998600745764536303228880906329743127772171480669979319929563071071666997633953079506791202297967) (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19338484457102661157198374406821338067045137590118860101673551314998600745764536303228880906329743127772171480669979319929563071071666997633953079506791202297967 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) * (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Int) = (4907047402127073653362978006748247743718676870774301973292192686349746178534007229455748579502541607374451923773518349934573040743579723947337411218506611732376129606897666241 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogK : Rat) * L2.lo)) = N3.frac (4907047402127073653362978006748247743718676870774301973292192686349746178534007229455748579502541607374451923773518349934573040743579723947337411218506611732376129606897666241) (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11680410196684574118420877650455512266991544276624429329245164798487372131647565329920317477606664441147278765170552653359693522936204712 : Int) * 1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 + (1042411373692436553965707391503123009511435963848259494596449964061748514685759098437190945904219813262584084561312626381276909541509035101967058019653 : Int) * 30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865) * (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) = (-19338484384133864998727815629221820661826526924318342632295386693247103261442140275225744015726376914476784552289093400637679224382283329728320622369097140922257 : Int) * 30843815868388188727504820350196511131531347866924414190546130689653124444374383441280458046861358933808631985426432793266152237360219865 * 1459030590778760549125513035935459490125239603880622964948451040680504119419462371869371086637894424958294735026070773148880687617511616288801905275743517016064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) = N3.frac (-19338484384133864998727815629221820661826526924318342632295386693247103261442140275225744015726376914476784552289093400637679224382283329728320622369097140922257) (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752895181963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19338484384133864998727815629221820661826526924318342632295386693247103261442140275225744015726376914476784552289093400637679224382283329728320622369097140922257 : Int) * 752895181963 + (1 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) * (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) = (-19338484384066038730343266196483358423574264891686930360429919957092298042272142402548467267919419600595097731390878743050527312722241062652112303039026338981777 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 * 752895181963 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) / q11EdgeS001G009082P04LogDown)) = N3.frac (-19338484384066038730343266196483358423574264891686930360429919957092298042272142402548467267919419600595097731390878743050527312722241062652112303039026338981777) (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19338484384066038730343266196483358423574264891686930360429919957092298042272142402548467267919419600595097731390878743050527312722241062652112303039026338981777 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240) * (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Int) = (4907047409092388749927961408208179392155190639060760170461725283908525543218949996935459056069780023398462555844417663539511203528275434043912425771671158360985418143856555839 : Int) * 51066070677256619219392956257741082154383386135821803773195786423817644179681183015427988032326304873540315725912477060210824066612906570108066684651023095562240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) / q11EdgeS001G009082P04LogDown)) + ((q11EdgeS001G009082P04LogK : Rat) * L2.hi)) = N3.frac (4907047409092388749927961408208179392155190639060760170461725283908525543218949996935459056069780023398462555844417663539511203528275434043912425771671158360985418143856555839) (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107866808431 : Int) * 4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 ≤ (4907047402127073653362978006748247743718676870774301973292192686349746178534007229455748579502541607374451923773518349934573040743579723947337411218506611732376129606897666241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4814999854752514535090598496948304950012556642087579099800369534952682782222920031349458143696305822897041686803496744497420015176518784197595111955137800366800006097473110016 rfl
  have hInt115 : (4907047402127073653362978006748247743718676870774301973292192686349746178534007229455748579502541607374451923773518349934573040743579723947337411218506611732376129606897666241 : Int) * 1099511627776 < ((1107866808431 : Int)+1) * 4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55040149716080895225654808271448520826313037918620143096262318515033833423555094481000309703953659824317158517441085493999211146886154510525871612197623633199993902526889983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogK : Rat) * L2.lo))) = N3.frac (1107866808431) 1099511627776 := root129_rdn_cert (1107866808431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107866810005 : Int)-1) * 4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 < (4907047409092388749927961408208179392155190639060760170461725283908525543218949996935459056069780023398462555844417663539511203528275434043912425771671158360985418143856555839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687012622563428549254891000406314083749888619987312198345487134614998039332290243683326460727951470404712138934952123218622237589942610164127916131767618751726244787927384063 rfl
  have hInt119 : (4907047409092388749927961408208179392155190639060760170461725283908525543218949996935459056069780023398462555844417663539511203528275434043912425771671158360985418143856555839 : Int) * 1099511627776 ≤ (1107866810005 : Int) * 4870040004468595430316253305219753470838869680006199242896631853467716615646475125830458453400259482721358845320937829991419226323404938708120983567335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2183027381905166881061362304813439387088981060018887044551144718852718576314184882147131992672308012316646706385985706772796988733462328543993067435567805248273755212072615936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) / q11EdgeS001G009082P04LogDown)) + ((q11EdgeS001G009082P04LogK : Rat) * L2.hi))) = N3.frac (1107866810005) 1099511627776 := root129_rup_cert (1107866810005 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P04LogPositive.lo = N3.frac (1107866808431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G009082P04LogPositive.hi = N3.frac (1107866810005) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107866808431 : Int) * 1099511627776 = (1107866808431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogK : Rat) * L2.lo))) = q11EdgeS001G009082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107866810005 : Int) * 1099511627776 = (1107866810005 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P04LogY * q11EdgeS001G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P04LogY) * q11EdgeS001G009082P04LogP6) / ((1 : Rat) - (q11EdgeS001G009082P04LogY ^ 2))))) + ((q11EdgeS001G009082P04LogUp - q11EdgeS001G009082P04LogDown) / q11EdgeS001G009082P04LogDown)) + ((q11EdgeS001G009082P04LogK : Rat) * L2.hi))) = q11EdgeS001G009082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P04LogValue : QI := ⟨((1107866808431 : Rat) / 1099511627776), ((1107866810005 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P04LogValue_exact : logI q11EdgeS001G009082P04LogArgument = q11EdgeS001G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P04LogArgument q11EdgeS001G009082P04LogK q11EdgeS001G009082P04LogPositive q11EdgeS001G009082P04LogValue q11EdgeS001G009082P04LogK_exact q11EdgeS001G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04LogArgument = N3.frac (68673153834622019705668045884694163522846441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (68673153834622019705668045884694163522846441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68673153834622019705668045884694163522846440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P04LogPositive.lo = N3.frac (1107866808431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G009082P04LogPositive.hi = N3.frac (1107866810005) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082P04LogValue.lo = N3.frac (1107866808431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G009082P04LogValue.hi = N3.frac (1107866810005) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107866808431 : Int) * 1099511627776 = (1107866808431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G009082P04LogPositive.lo = q11EdgeS001G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107866810005 : Int) * 1099511627776 = (1107866810005 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082P04LogPositive.hi = q11EdgeS001G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P04AtanMagnitude : Rat := ((8275505933348243506771 : Rat) / 434919971650000000000)
def q11EdgeS001G009082P04AtanReduced : Rat := ((434919971650000000000 : Rat) / 8275505933348243506771)
def q11EdgeS001G009082P04AtanRatio : Rat := ((434919971650000000000 : Rat) / 8275505933348243506771)
def q11EdgeS001G009082P04AtanDown : Rat := ((28892467109 : Rat) / 549755813888)
def q11EdgeS001G009082P04AtanUp : Rat := ((57784934219 : Rat) / 1099511627776)
def q11EdgeS001G009082P04AtanIndex : Nat := 0
theorem q11EdgeS001G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P04AtanArgument = q11EdgeS001G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P04AtanArgument = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (8275505933348243506771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8275505933348243506771 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P04AtanMagnitude = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8275505933348243506771 : Int) * 434919971650000000000 = (8275505933348243506771 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P04AtanArgument = q11EdgeS001G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P04AtanMagnitude = q11EdgeS001G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P04AtanMagnitude = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (8275505933348243506771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7840585961698243506770 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (8275505933348243506771 : Int) = (434919971650000000000 : Int) * 1 * (8275505933348243506771 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P04AtanMagnitude) = N3.frac (434919971650000000000) (8275505933348243506771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P04AtanReduced = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hInt14 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 8275505933348243506771 = (434919971650000000000 : Int) * 8275505933348243506771 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P04AtanMagnitude) = q11EdgeS001G009082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P04AtanIndex_exact : atIdx q11EdgeS001G009082P04AtanReduced = q11EdgeS001G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P04AtanReduced = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8275505933348243506771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8275505933348243506770 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 8275505933348243506771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4796146160148243506770 rfl
  have hBridge13 : q11EdgeS001G009082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P04AtanIndex]
theorem q11EdgeS001G009082P04AtanRatio_exact : (q11EdgeS001G009082P04AtanReduced - (q11EdgeS001G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P04AtanReduced * ((q11EdgeS001G009082P04AtanIndex : Rat) / 4)) = q11EdgeS001G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P04AtanReduced = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 8275505933348243506771) * (8275505933348243506771 : Int) = (434919971650000000000 : Int) * 8275505933348243506771 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P04AtanReduced - ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (8275505933348243506771) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8275505933348243506771 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P04AtanReduced * ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P04AtanReduced * ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (8275505933348243506771 : Int) = (434919971650000000000 : Int) * 8275505933348243506771 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P04AtanReduced - ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P04AtanReduced * ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (8275505933348243506771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P04AtanRatio = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hInt35 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8275505933348243506771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 8275505933348243506771 = (434919971650000000000 : Int) * 8275505933348243506771 := rfl
  have hBridge38 : ((q11EdgeS001G009082P04AtanReduced - ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P04AtanReduced * ((q11EdgeS001G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P04AtanDown_exact : rdn q11EdgeS001G009082P04AtanRatio = q11EdgeS001G009082P04AtanDown := by
  have hBridge1 : q11EdgeS001G009082P04AtanRatio = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hInt2 : 0 < (8275505933348243506771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57784934218 : Int) * 8275505933348243506771 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1986329025792127409922 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((57784934218 : Int)+1) * 8275505933348243506771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6289176907556116096848 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P04AtanRatio) = N3.frac (57784934218) 1099511627776 := root129_rdn_cert (57784934218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57784934218 : Int) * 549755813888 = (28892467109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P04AtanRatio) = q11EdgeS001G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P04AtanUp_exact : rup q11EdgeS001G009082P04AtanRatio = q11EdgeS001G009082P04AtanUp := by
  have hBridge1 : q11EdgeS001G009082P04AtanRatio = N3.frac (434919971650000000000) (8275505933348243506771) := rfl
  have hInt2 : 0 < (8275505933348243506771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57784934219 : Int)-1) * 8275505933348243506771 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986329025792127409921 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (57784934219 : Int) * 8275505933348243506771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6289176907556116096849 rfl
  have hBridge5 : (rup q11EdgeS001G009082P04AtanRatio) = N3.frac (57784934219) 1099511627776 := root129_rup_cert (57784934219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P04AtanUp = N3.frac (57784934219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57784934219 : Int) * 1099511627776 = (57784934219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P04AtanRatio) = q11EdgeS001G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P04AtanH0 : Rat := ((793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G009082P04AtanH1 : Rat := ((874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G009082P04AtanH2 : Rat := ((1735816115089812306989613359087749847350673223898921855239312004914603047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G009082P04AtanH3 : Rat := ((820332595930489398026073851640353865647001472589 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G009082P04AtanH4 : Rat := ((301548457458129855371005 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P04AtanP1 : Rat := ((834774655644646817881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G009082P04AtanP2 : Rat := ((696848725706638675402488731914099181330161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G009082P04AtanP3 : Rat := ((581711655038170245039983942539838861667050517352570493499408841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G009082P04AtanP4 : Rat := ((485598146518966145479164486896997481673348691734729013992358099139852560505288285921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G009082P04AtanP5 : Rat := ((405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G009082P04AtanP6 : Rat := ((338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G009082P04AtanH6_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 6 0 = q11EdgeS001G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P04AtanH5_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 5 1 = q11EdgeS001G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-834774655644646817881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH6)) = q11EdgeS001G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 5 0 q11EdgeS001G009082P04AtanH6 q11EdgeS001G009082P04AtanH5 q11EdgeS001G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_276add4fe3a365cb : q11EdgeS001G009082P04AtanH4 = N3.frac (301548457458129855371005) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanH4_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 4 2 = q11EdgeS001G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH4 = N3.frac (301548457458129855371005) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_276add4fe3a365cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-834774655644646817881 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-75888605058604256171 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH5) = N3.frac (-75888605058604256171) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-75888605058604256171 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301548457458129855371005 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH5)) = N3.frac (301548457458129855371005) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301548457458129855371005 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301548457458129855371005 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH5)) = q11EdgeS001G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 4 1 q11EdgeS001G009082P04AtanH5 q11EdgeS001G009082P04AtanH4 q11EdgeS001G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b89a61f96fffa89 : q11EdgeS001G009082P04AtanH3 = N3.frac (820332595930489398026073851640353865647001472589) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanH3_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 3 3 = q11EdgeS001G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH3 = N3.frac (820332595930489398026073851640353865647001472589) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b89a61f96fffa89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH4 = N3.frac (301548457458129855371005) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_276add4fe3a365cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-834774655644646817881 : Int) * (301548457458129855371005 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-251725009734784780499838108936476129922940405 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH4) = N3.frac (-251725009734784780499838108936476129922940405) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-251725009734784780499838108936476129922940405 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820332595930489398026073851640353865647001472589 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH4)) = N3.frac (820332595930489398026073851640353865647001472589) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820332595930489398026073851640353865647001472589 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820332595930489398026073851640353865647001472589 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH4)) = q11EdgeS001G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 3 2 q11EdgeS001G009082P04AtanH4 q11EdgeS001G009082P04AtanH3 q11EdgeS001G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7e9b296b1c6e82e : q11EdgeS001G009082P04AtanH2 = N3.frac (1735816115089812306989613359087749847350673223898921855239312004914603047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanH2_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 2 4 = q11EdgeS001G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH2 = N3.frac (1735816115089812306989613359087749847350673223898921855239312004914603047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b7e9b296b1c6e82e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH3 = N3.frac (820332595930489398026073851640353865647001472589) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b89a61f96fffa89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-834774655644646817881 : Int) * (820332595930489398026073851640353865647001472589 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-684792860281953488789023641212113333401247417603111332328819896563909 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH3) = N3.frac (-684792860281953488789023641212113333401247417603111332328819896563909) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-684792860281953488789023641212113333401247417603111332328819896563909 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735816115089812306989613359087749847350673223898921855239312004914603047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH3)) = N3.frac (1735816115089812306989613359087749847350673223898921855239312004914603047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735816115089812306989613359087749847350673223898921855239312004914603047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735816115089812306989613359087749847350673223898921855239312004914603047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH3)) = q11EdgeS001G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 2 3 q11EdgeS001G009082P04AtanH3 q11EdgeS001G009082P04AtanH2 q11EdgeS001G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13df1effc1655ca3 : q11EdgeS001G009082P04AtanH1 = N3.frac (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanH1_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 1 5 = q11EdgeS001G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH1 = N3.frac (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13df1effc1655ca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH2 = N3.frac (1735816115089812306989613359087749847350673223898921855239312004914603047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b7e9b296b1c6e82e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-834774655644646817881 : Int) * (1735816115089812306989613359087749847350673223898921855239312004914603047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1449015299736526697601215750638273240002906236641115238688868035306653474725294872396816683407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH2) = N3.frac (-1449015299736526697601215750638273240002906236641115238688868035306653474725294872396816683407) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1449015299736526697601215750638273240002906236641115238688868035306653474725294872396816683407 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH2)) = N3.frac (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH2)) = q11EdgeS001G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 1 4 q11EdgeS001G009082P04AtanH2 q11EdgeS001G009082P04AtanH1 q11EdgeS001G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19ee899f706a1d07 : q11EdgeS001G009082P04AtanH0 = N3.frac (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanH0_exact : hsum (-q11EdgeS001G009082P04AtanDown ^ 2) 0 6 = q11EdgeS001G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge8 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (-834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P04AtanH0 = N3.frac (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19ee899f706a1d07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P04AtanH1 = N3.frac (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13df1effc1655ca3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-834774655644646817881 : Int) * (874639417402199249284731905920467086265012620511204747434902416423025655927490555722958726786673 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-730126818475155391784540555114779857845552520287823173951185971567767715925880677141070719149069868810143025768899913 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH1) = N3.frac (-730126818475155391784540555114779857845552520287823173951185971567767715925880677141070719149069868810143025768899913) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-730126818475155391784540555114779857845552520287823173951185971567767715925880677141070719149069868810143025768899913 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH1)) = N3.frac (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P04AtanDown ^ 2)) * q11EdgeS001G009082P04AtanH1)) = q11EdgeS001G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P04AtanDown ^ 2) 0 5 q11EdgeS001G009082P04AtanH1 q11EdgeS001G009082P04AtanH0 q11EdgeS001G009082P04AtanH1_exact hBridge33
theorem q11EdgeS001G009082P04AtanP0_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cc3278e7590101f : q11EdgeS001G009082P04AtanP1 = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP1_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP1 = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cc3278e7590101f
  have hBridge2 : q11EdgeS001G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP0 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834774655644646817881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (834774655644646817881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP0 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 0 q11EdgeS001G009082P04AtanP0 q11EdgeS001G009082P04AtanP1 q11EdgeS001G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b65a6379c7ba0812 : q11EdgeS001G009082P04AtanP2 = N3.frac (696848725706638675402488731914099181330161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP2_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP2 = N3.frac (696848725706638675402488731914099181330161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b65a6379c7ba0812
  have hBridge2 : q11EdgeS001G009082P04AtanP1 = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cc3278e7590101f
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834774655644646817881 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (696848725706638675402488731914099181330161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP1 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (696848725706638675402488731914099181330161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696848725706638675402488731914099181330161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (696848725706638675402488731914099181330161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP1 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 1 q11EdgeS001G009082P04AtanP1 q11EdgeS001G009082P04AtanP2 q11EdgeS001G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_328bd3aa5fed011c : q11EdgeS001G009082P04AtanP3 = N3.frac (581711655038170245039983942539838861667050517352570493499408841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP3_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP3 = N3.frac (581711655038170245039983942539838861667050517352570493499408841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_328bd3aa5fed011c
  have hBridge2 : q11EdgeS001G009082P04AtanP2 = N3.frac (696848725706638675402488731914099181330161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b65a6379c7ba0812
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696848725706638675402488731914099181330161 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (581711655038170245039983942539838861667050517352570493499408841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP2 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (581711655038170245039983942539838861667050517352570493499408841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581711655038170245039983942539838861667050517352570493499408841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (581711655038170245039983942539838861667050517352570493499408841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP2 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 2 q11EdgeS001G009082P04AtanP2 q11EdgeS001G009082P04AtanP3 q11EdgeS001G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f8d15e3faafcfcb : q11EdgeS001G009082P04AtanP4 = N3.frac (485598146518966145479164486896997481673348691734729013992358099139852560505288285921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP4_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP4 = N3.frac (485598146518966145479164486896997481673348691734729013992358099139852560505288285921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f8d15e3faafcfcb
  have hBridge2 : q11EdgeS001G009082P04AtanP3 = N3.frac (581711655038170245039983942539838861667050517352570493499408841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_328bd3aa5fed011c
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581711655038170245039983942539838861667050517352570493499408841 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (485598146518966145479164486896997481673348691734729013992358099139852560505288285921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP3 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (485598146518966145479164486896997481673348691734729013992358099139852560505288285921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485598146518966145479164486896997481673348691734729013992358099139852560505288285921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (485598146518966145479164486896997481673348691734729013992358099139852560505288285921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP3 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 3 q11EdgeS001G009082P04AtanP3 q11EdgeS001G009082P04AtanP4 q11EdgeS001G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c82393ead11295d9 : q11EdgeS001G009082P04AtanP5 = N3.frac (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP5_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP5 = N3.frac (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c82393ead11295d9
  have hBridge2 : q11EdgeS001G009082P04AtanP4 = N3.frac (485598146518966145479164486896997481673348691734729013992358099139852560505288285921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f8d15e3faafcfcb
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (485598146518966145479164486896997481673348691734729013992358099139852560505288285921 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP4 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP4 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 4 q11EdgeS001G009082P04AtanP4 q11EdgeS001G009082P04AtanP5 q11EdgeS001G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f02547f2620df373 : q11EdgeS001G009082P04AtanP6 = N3.frac (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanP6_exact : (q11EdgeS001G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P04AtanP6 = N3.frac (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f02547f2620df373
  have hBridge2 : q11EdgeS001G009082P04AtanP5 = N3.frac (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c82393ead11295d9
  have hBridge3 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28892467109 : Int) * (28892467109 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (834774655644646817881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P04AtanDown ^ 2) = (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanDown) := pow_two q11EdgeS001G009082P04AtanDown
  have hBridge10 : (q11EdgeS001G009082P04AtanDown ^ 2) = N3.frac (834774655644646817881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405365025542048714971412467134804593764470023211554613386088369491944590208612530876488243246517543353401 : Int) * (834774655644646817881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P04AtanP5 * (q11EdgeS001G009082P04AtanDown ^ 2)) = N3.frac (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P04AtanP5 * (q11EdgeS001G009082P04AtanDown ^ 2)) = q11EdgeS001G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P04AtanDown ^ 2) 5 q11EdgeS001G009082P04AtanP5 q11EdgeS001G009082P04AtanP6 q11EdgeS001G009082P04AtanP5_exact hBridge19
def q11EdgeS001G009082P04AtanSeries : QI := ⟨((90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Rat) / (4095 * 2 ^ 507)), ((90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G009082P04AtanShifted : QI := ⟨((90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Rat) / (4095 * 2 ^ 507)), ((90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G009082P04AtanPositive : QI := ⟨((49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Rat) / (78105926513671875 * 2 ^ 507)), ((49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G009082P04AtanValue : QI := ⟨((834688502677 : Rat) / 549755813888), ((417344251339 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_78df492c0f95aa36 : q11EdgeS001G009082P04AtanSeries.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_931093747c2e513c : q11EdgeS001G009082P04AtanSeries.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanSeries_exact : atser q11EdgeS001G009082P04AtanRatio = q11EdgeS001G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P04AtanRatio q11EdgeS001G009082P04AtanDown q11EdgeS001G009082P04AtanUp q11EdgeS001G009082P04AtanH0 q11EdgeS001G009082P04AtanP6 q11EdgeS001G009082P04AtanSeries
    q11EdgeS001G009082P04AtanDown_exact q11EdgeS001G009082P04AtanUp_exact q11EdgeS001G009082P04AtanH0_exact q11EdgeS001G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04AtanDown = N3.frac (28892467109) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P04AtanUp = N3.frac (57784934219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P04AtanH0 = N3.frac (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19ee899f706a1d07
  have hBridge7 : q11EdgeS001G009082P04AtanP6 = N3.frac (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f02547f2620df373
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28892467109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28892467109 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (28892467109 : Int) * (793614318100837545527760907863780474452561991172295581651886409058025983197457885248970536979330829449851477258816510647 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (22929475582959912129513122076870256810517062110729098444903151961513135391999938601968577515785384202709522371635417514134595809523 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) = N3.frac (22929475582959912129513122076870256810517062110729098444903151961513135391999938601968577515785384202709522371635417514134595809523) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28892467109 : Int) * (338388449607247177829386168382961554074533889717273989664773190032537644437356744231851938857297768053258285809266416468963281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) = N3.frac (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat)) = N3.frac (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((22929475582959912129513122076870256810517062110729098444903151961513135391999938601968577515785384202709522371635417514134595809523 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) - ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat))) = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((22929475582959912129513122076870256810517062110729098444903151961513135391999938601968577515785384202709522371635417514134595809523 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9776877150342893053468613883664252417109995343162172055530665328960100531710666543618107613592354808097875983025951385247817515621224629 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (90090113953006179405070489190379692394422755581931101801921495814734456488481652961071956842920145270211470937439916144620334617826259643158376672445828791 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) + ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat))) = N3.frac (90090113953006179405070489190379692394422755581931101801921495814734456488481652961071956842920145270211470937439916144620334617826259643158376672445828791) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57784934219 : Int) * 549755813888 - (28892467109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G009082P04AtanUp - q11EdgeS001G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((90090113953006179405070489190379692394422755581931101801921495814734456488481652961071956842920145270211470937439916144620334617826259643158376672445828791 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) + ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P04AtanUp - q11EdgeS001G009082P04AtanDown)) = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P04AtanSeries.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78df492c0f95aa36
  have hBridge52 : q11EdgeS001G009082P04AtanSeries.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_931093747c2e513c
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) - ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat))) = q11EdgeS001G009082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanH0) + ((q11EdgeS001G009082P04AtanDown * q11EdgeS001G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P04AtanUp - q11EdgeS001G009082P04AtanDown)) = q11EdgeS001G009082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86dbb3ffbf473755 : q11EdgeS001G009082P04AtanShifted.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bd6803bf315028c : q11EdgeS001G009082P04AtanShifted.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanShifted_exact : atanS q11EdgeS001G009082P04AtanReduced = q11EdgeS001G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P04AtanReduced q11EdgeS001G009082P04AtanRatio q11EdgeS001G009082P04AtanIndex q11EdgeS001G009082P04AtanSeries q11EdgeS001G009082P04AtanShifted
    q11EdgeS001G009082P04AtanIndex_exact q11EdgeS001G009082P04AtanRatio_exact q11EdgeS001G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04AtanSeries.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78df492c0f95aa36
  have hBridge5 : q11EdgeS001G009082P04AtanSeries.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_931093747c2e513c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P04AtanSeries.lo) = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P04AtanSeries.hi) = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P04AtanShifted.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86dbb3ffbf473755
  have hBridge17 : q11EdgeS001G009082P04AtanShifted.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd6803bf315028c
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P04AtanSeries.lo) = q11EdgeS001G009082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P04AtanSeries.hi) = q11EdgeS001G009082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6590986544db98bf : q11EdgeS001G009082P04AtanPositive.lo = N3.frac (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9573673778a593c7 : q11EdgeS001G009082P04AtanPositive.hi = N3.frac (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P04AtanPositive_exact : atanP q11EdgeS001G009082P04AtanMagnitude = q11EdgeS001G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P04AtanMagnitude q11EdgeS001G009082P04AtanReduced q11EdgeS001G009082P04AtanShifted q11EdgeS001G009082P04AtanPositive
    q11EdgeS001G009082P04AtanReduced_exact q11EdgeS001G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04AtanMagnitude = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (8275505933348243506771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7840585961698243506770 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P04AtanShifted.lo = N3.frac (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86dbb3ffbf473755
  have hBridge24 : q11EdgeS001G009082P04AtanShifted.hi = N3.frac (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd6803bf315028c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (90090113954566672607407401810925058685438748748684093671332269357552846106360790811470753255809873479689620305347568889120110023192087214008802151978208951 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P04AtanShifted.hi) = N3.frac (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (90090113953006173245637884474357068709196008873452079022624429622566061504162495716208621865200222790803674374256387042958465311476886937033341831074312521 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P04AtanShifted.lo) = N3.frac (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P04AtanPositive.lo = N3.frac (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6590986544db98bf
  have hBridge46 : q11EdgeS001G009082P04AtanPositive.hi = N3.frac (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9573673778a593c7
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P04AtanShifted.hi) = q11EdgeS001G009082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P04AtanShifted.lo) = q11EdgeS001G009082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P04AtanValue_exact : atanI q11EdgeS001G009082P04AtanArgument = q11EdgeS001G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P04AtanArgument q11EdgeS001G009082P04AtanMagnitude q11EdgeS001G009082P04AtanPositive q11EdgeS001G009082P04AtanValue
    q11EdgeS001G009082P04AtanMagnitude_exact q11EdgeS001G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04AtanArgument = N3.frac (8275505933348243506771) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (8275505933348243506771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8275505933348243506771 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P04AtanPositive.lo = N3.frac (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6590986544db98bf
  have hBridge10 : q11EdgeS001G009082P04AtanPositive.hi = N3.frac (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9573673778a593c7
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1669377005354 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22965789581649552966981162994821430203192883565467396183413422317581492426513362348087399177346314236660252605689963577257391251330266047517937088185351431109205752283136 rfl
  have hInt13 : (49687413577910688004379131011525127028256932632441678417746294914952830661750185561462467067444449687656680911529590785398955233371637730627919985096440454036817892693861 : Int) * 1099511627776 < ((1669377005354 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9760124821023056793038397084546290813230820483718029385273291921563204585882004600757793762288884795402445078641966331880168967310848905004964084857848568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P04AtanPositive.lo) = N3.frac (1669377005354) 1099511627776 := root129_rdn_cert (1669377005354 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1669377005356 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22965918934226228497846955472273509477320032800148766119952509268540483308644404850526077666724551079850297808618870701697318272722449785534091775855691564562749170122751 rfl
  have hInt17 : (49687413577940452167784519260764899797978408375405045622542842141081531848931202580977857060048267088824054953831892410864781049210960959675245441846534922499078394652827 : Int) * 1099511627776 ≤ (1669377005356 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9759995468446381262172604607094211539103671249036659448734204970604213703750962098319115272910647952212399875713059207440241945918665166988809397187508435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G009082P04AtanPositive.hi) = N3.frac (1669377005356) 1099511627776 := root129_rup_cert (1669377005356 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P04AtanValue.lo = N3.frac (834688502677) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G009082P04AtanValue.hi = N3.frac (417344251339) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669377005354 : Int) * 549755813888 = (834688502677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P04AtanPositive.lo) = q11EdgeS001G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669377005356 : Int) * 274877906944 = (417344251339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P04AtanPositive.hi) = q11EdgeS001G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P04 : EV := ⟨⟨((-756686334215 : Rat) / 1099511627776), ((-378343166457 : Rat) / 549755813888)⟩, ⟨((1107866808431 : Rat) / 2199023255552), ((1107866810005 : Rat) / 2199023255552)⟩, ⟨((834688502677 : Rat) / 549755813888), ((417344251339 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G009082P04AtU_exact : edge q11EdgeS001G009082P04U q11EdgeS001G009082Y = q11EdgeS001G009082P04 := by
  refine q11Edge082_exact q11EdgeS001G009082P04U q11EdgeS001G009082Y q11EdgeS001G009082P04LogArgument q11EdgeS001G009082P04AtanArgument q11EdgeS001G009082P04LogValue q11EdgeS001G009082P04AtanValue q11EdgeS001G009082P04
    q11EdgeS001G009082P04LogArgument_exact q11EdgeS001G009082P04AtanArgument_exact q11EdgeS001G009082P04LogValue_exact q11EdgeS001G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P04U = N3.frac (8275505933348243506771) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (8275505933348243506771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8275505933348243506771 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P04LogValue.lo = N3.frac (1107866808431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G009082P04LogValue.hi = N3.frac (1107866810005) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107866808431 : Int) * (2199023255552 : Int) = (1107866808431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) = N3.frac (1107866808431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107866810005 : Int) * (2199023255552 : Int) = (1107866810005 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) = N3.frac (1107866810005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P04AtanValue.lo = N3.frac (834688502677) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G009082P04AtanValue.hi = N3.frac (417344251339) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107866808431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091156447121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091156447121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8275505933348243506771 : Int) * (-1091156447121 : Int) * (11010980089791012263940891607040000 : Int) = (-9029871652361024416474202266956291 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9029871652361024416474202266956291) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (834688502677 : Int) * (4301164097574614165601910784 : Int) = (567222968626346545479765625 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.lo) = N3.frac (567222968626346545479765625) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9029871652361024416474202266956291 : Int) * 4301164097574614165601910784 + (567222968626346545479765625 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (-7577780852677577260046002266956291 : Int) * 11010980089791012263940891607040000 * 4301164097574614165601910784 := rfl
  have hBridge57 : ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.lo)) = N3.frac (-7577780852677577260046002266956291) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107866810005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091156445547 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091156445547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8275505933348243506771 : Int) * (-1091156445547 : Int) * (11010980089791012263940891607040000 : Int) = (-9029871639335378077384066987298737 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9029871639335378077384066987298737) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (417344251339 : Int) * (2150582048787307082800955392 : Int) = (283611484313513053967734375 : Int) * 1001442805299212729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.hi) = N3.frac (283611484313513053967734375) (2150582048787307082800955392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9029871639335378077384066987298737 : Int) * 2150582048787307082800955392 + (283611484313513053967734375 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (-7577780839650191241069266987298737 : Int) * 11010980089791012263940891607040000 * 2150582048787307082800955392 := rfl
  have hBridge77 : ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.hi)) = N3.frac (-7577780839650191241069266987298737) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-756686334215 : Int) * 11010980089791012263940891607040000 ≤ (-7577780852677577260046002266956291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984394166359298387260272420061184 rfl
  have hInt80 : (-7577780852677577260046002266956291 : Int) * 1099511627776 < ((-756686334215 : Int)+1) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10026585923431713876680619186978815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.lo))) = N3.frac (-756686334215) 1099511627776 := root129_rdn_cert (-756686334215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-756686332914 : Int)-1) * 11010980089791012263940891607040000 < (-7577780839650191241069266987298737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10472684829457988474624961662681087 rfl
  have hInt84 : (-7577780839650191241069266987298737 : Int) * 1099511627776 ≤ (-756686332914 : Int) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538295260333023789315929944358912 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.hi))) = N3.frac (-756686332914) 1099511627776 := root129_rup_cert (-756686332914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P04.g.lo = N3.frac (-756686334215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-756686334215 : Int) * 1099511627776 = (-756686334215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.lo))) = q11EdgeS001G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P04.g.hi = N3.frac (-378343166457) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-756686332914 : Int) * 549755813888 = (-378343166457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P04AtanValue.hi))) = q11EdgeS001G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P04.l.lo = N3.frac (1107866808431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107866808431 : Int) * 2199023255552 = (1107866808431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.lo) = q11EdgeS001G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P04.l.hi = N3.frac (1107866810005) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107866810005 : Int) * 2199023255552 = (1107866810005 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P04LogValue.hi) = q11EdgeS001G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P04.a.lo = N3.frac (834688502677) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (834688502677 : Int) * 549755813888 = (834688502677 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G009082P04AtanValue.lo = q11EdgeS001G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P04.a.hi = N3.frac (417344251339) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417344251339 : Int) * 274877906944 = (417344251339 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G009082P04AtanValue.hi = q11EdgeS001G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P04_exact : edge (q11EdgeS001G009082X - pinnedEdge 4) q11EdgeS001G009082Y = q11EdgeS001G009082P04 := by
  rw [q11EdgeS001G009082P04U_exact]
  exact q11EdgeS001G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
