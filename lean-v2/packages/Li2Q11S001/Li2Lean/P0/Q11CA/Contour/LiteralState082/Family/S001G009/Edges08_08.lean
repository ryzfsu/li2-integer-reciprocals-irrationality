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
def q11EdgeS001G009082P08U : Rat := ((5771898920100211684271 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082P08LogArgument : Rat := ((33503972525594026628162874156304430588801441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082P08AtanArgument : Rat := ((5771898920100211684271 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082P08U_exact : q11EdgeS001G009082X - pinnedEdge 8 = q11EdgeS001G009082P08U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (40 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (5771898920100211684271 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 8) = N3.frac (5771898920100211684271) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P08U = N3.frac (5771898920100211684271) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5771898920100211684271 : Int) * 5007214026496063645000 = (5771898920100211684271 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 8) = q11EdgeS001G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P08LogArgument_exact : q11EdgeS001G009082P08U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P08LogArgument := by
  have hBridge1 : q11EdgeS001G009082P08U = N3.frac (5771898920100211684271) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5771898920100211684271 : Int) * (5771898920100211684271 : Int) * (25072192307138922358311448679890686025000000 : Int) = (33314817143853989824440374156304430588801441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082P08U * q11EdgeS001G009082P08U) = N3.frac (33314817143853989824440374156304430588801441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08U ^ 2) = (q11EdgeS001G009082P08U * q11EdgeS001G009082P08U) := pow_two q11EdgeS001G009082P08U
  have hBridge8 : (q11EdgeS001G009082P08U ^ 2) = N3.frac (33314817143853989824440374156304430588801441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33314817143853989824440374156304430588801441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P08U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P08LogArgument = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 = (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P08U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P08AtanArgument_exact : q11EdgeS001G009082P08U / q11EdgeS001G009082Y = q11EdgeS001G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P08U = N3.frac (5771898920100211684271) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5771898920100211684271 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (5771898920100211684271 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P08U / q11EdgeS001G009082Y) = N3.frac (5771898920100211684271) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P08AtanArgument = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5771898920100211684271 : Int) * 434919971650000000000 = (5771898920100211684271 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P08U / q11EdgeS001G009082Y) = q11EdgeS001G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P08LogK : Int := 1
def q11EdgeS001G009082P08LogDown : Rat := ((367319368379 : Rat) / 549755813888)
def q11EdgeS001G009082P08LogUp : Rat := ((734638736759 : Rat) / 1099511627776)
def q11EdgeS001G009082P08LogY : Rat := ((-182436445509 : Rat) / 917075182267)
theorem q11EdgeS001G009082P08LogK_exact : logRed q11EdgeS001G009082P08LogArgument = q11EdgeS001G009082P08LogK := by
  have hBridge1 : q11EdgeS001G009082P08LogArgument = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4071577178941590865351462259460684866848161 : Int) * 33503972525594026628162874156304430588801441 + (-5440848900167892232297337856640882877988893 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P08LogArgument.num = (33503972525594026628162874156304430588801441 : Int) ∧ q11EdgeS001G009082P08LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (4071577178941590865351462259460684866848161) (-5440848900167892232297337856640882877988893) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33503972525594026628162874156304430588801441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33503972525594026628162874156304430588801441 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33503972525594026628162874156304430588801441 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33503972525594026628162874156304430588801441 : Int) * 1 * (25072192307138922358311448679890686025000000 : Int) = (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt41 : (4 : Int) * 25072192307138922358311448679890686025000000 < (33503972525594026628162874156304430588801441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223148348226390451242827749350547666404322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33503972525594026628162874156304430588801441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G009082P08LogDown_exact : rdn (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK) = q11EdgeS001G009082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogArgument = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50144384614277844716622897359781372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33503972525594026628162874156304430588801441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK) = N3.frac (33503972525594026628162874156304430588801441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50144384614277844716622897359781372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734638736758 : Int) * 50144384614277844716622897359781372050000000 ≤ (33503972525594026628162874156304430588801441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37903106226920647801246531421869696864425216 rfl
  have hInt18 : (33503972525594026628162874156304430588801441 : Int) * 1099511627776 < ((734638736758 : Int)+1) * 50144384614277844716622897359781372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12241278387357196915376365937911675185574783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK)) = N3.frac (734638736758) 1099511627776 := root129_rdn_cert (734638736758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P08LogDown = N3.frac (367319368379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734638736758 : Int) * 549755813888 = (367319368379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK)) = q11EdgeS001G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P08LogUp_exact : rup (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK) = q11EdgeS001G009082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogArgument = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50144384614277844716622897359781372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33503972525594026628162874156304430588801441 : Int) * 1 * (50144384614277844716622897359781372050000000 : Int) = (33503972525594026628162874156304430588801441 : Int) * 25072192307138922358311448679890686025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK) = N3.frac (33503972525594026628162874156304430588801441) (50144384614277844716622897359781372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50144384614277844716622897359781372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734638736759 : Int)-1) * 50144384614277844716622897359781372050000000 < (33503972525594026628162874156304430588801441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37903106226920647801246531421869696864425215 rfl
  have hInt18 : (33503972525594026628162874156304430588801441 : Int) * 1099511627776 ≤ (734638736759 : Int) * 50144384614277844716622897359781372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12241278387357196915376365937911675185574784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK)) = N3.frac (734638736759) 1099511627776 := root129_rup_cert (734638736759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P08LogUp = N3.frac (734638736759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734638736759 : Int) * 1099511627776 = (734638736759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P08LogArgument / pow2z q11EdgeS001G009082P08LogK)) = q11EdgeS001G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P08LogY_exact : logCoordinate q11EdgeS001G009082P08LogDown = q11EdgeS001G009082P08LogY := by
  have hBridge1 : q11EdgeS001G009082P08LogDown = N3.frac (367319368379) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367319368379 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182436445509 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P08LogDown - (1 : Rat)) = N3.frac (-182436445509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367319368379 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917075182267 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P08LogDown + (1 : Rat)) = N3.frac (917075182267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182436445509 : Int) * 549755813888 * (917075182267 : Int) = (-182436445509 : Int) * 549755813888 * (917075182267 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P08LogDown - (1 : Rat)) / (q11EdgeS001G009082P08LogDown + (1 : Rat))) = N3.frac (-182436445509) (917075182267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P08LogDown = ((q11EdgeS001G009082P08LogDown - (1 : Rat)) / (q11EdgeS001G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P08LogDown = N3.frac (-182436445509) (917075182267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt23 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182436445509 : Int) * 917075182267 = (-182436445509 : Int) * 917075182267 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P08LogDown = q11EdgeS001G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P08LogH0 : Rat := ((164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828 : Rat) / 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865)
def q11EdgeS001G009082P08LogH1 : Rat := ((197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369 : Rat) / 577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355)
def q11EdgeS001G009082P08LogH2 : Rat := ((47141742706475863891959952705629099794018593265606932129010794945826715488 : Rat) / 229028945928155696401171901981746430394535891196848921315855279717182509065)
def q11EdgeS001G009082P08LogH3 : Rat := ((8027829504333685408420613706044960275445181092935 : Rat) / 54464119678076922384369664035544340819149896485117)
def q11EdgeS001G009082P08LogH4 : Rat := ((9550843299080188920273908 : Rat) / 83261662103075075854669611)
def q11EdgeS001G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P08LogP1 : Rat := ((33283056649958326269081 : Rat) / 841026889930051271259289)
def q11EdgeS001G009082P08LogP2 : Rat := ((1107761859964335164206013869577148709216584561 : Rat) / 707326229585414576420385247214861569079868785521)
def q11EdgeS001G009082P08LogP3 : Rat := ((36869700739856169680181327229252100932047621007659240529712676258441 : Rat) / 594880379034170640003043901251289429596197119991815380041182544719954569)
def q11EdgeS001G009082P08LogP4 : Rat := ((1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721 : Rat) / 500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441)
def q11EdgeS001G009082P08LogP5 : Rat := ((40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401 : Rat) / 420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449)
def q11EdgeS001G009082P08LogP6 : Rat := ((1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481 : Rat) / 353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761)
theorem q11EdgeS001G009082P08LogH6_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 6 0 = q11EdgeS001G009082P08LogH6 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P08LogH5_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 5 1 = q11EdgeS001G009082P08LogH5 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841026889930051271259289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH6)) = q11EdgeS001G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 5 0 q11EdgeS001G009082P08LogH6 q11EdgeS001G009082P08LogH5 q11EdgeS001G009082P08LogH6_exact hBridge32
theorem q11EdgeS001G009082P08LogH4_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 4 2 = q11EdgeS001G009082P08LogH4 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH4 = N3.frac (9550843299080188920273908) (83261662103075075854669611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9251295789230563983852179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (1 : Int) * (9251295789230563983852179 : Int) = (33283056649958326269081 : Int) * 841026889930051271259289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH5) = N3.frac (33283056649958326269081) (9251295789230563983852179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9251295789230563983852179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83261662103075075854669611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9251295789230563983852179 + (33283056649958326269081 : Int) * 9) * (83261662103075075854669611 : Int) = (9550843299080188920273908 : Int) * 9 * 9251295789230563983852179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH5)) = N3.frac (9550843299080188920273908) (83261662103075075854669611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83261662103075075854669611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83261662103075075854669611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9550843299080188920273908 : Int) * 83261662103075075854669611 = (9550843299080188920273908 : Int) * 83261662103075075854669611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH5)) = q11EdgeS001G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 4 1 q11EdgeS001G009082P08LogH5 q11EdgeS001G009082P08LogH4 q11EdgeS001G009082P08LogH5_exact hBridge32
theorem q11EdgeS001G009082P08LogH3_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 3 3 = q11EdgeS001G009082P08LogH3 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH3 = N3.frac (8027829504333685408420613706044960275445181092935) (54464119678076922384369664035544340819149896485117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH4 = N3.frac (9550843299080188920273908) (83261662103075075854669611) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83261662103075075854669611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7780588525439560340624237719363477259878556640731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (9550843299080188920273908 : Int) * (7780588525439560340624237719363477259878556640731 : Int) = (35320139842017866828053712383069002223803493172 : Int) * 841026889930051271259289 * 83261662103075075854669611 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH4) = N3.frac (35320139842017866828053712383069002223803493172) (7780588525439560340624237719363477259878556640731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7780588525439560340624237719363477259878556640731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54464119678076922384369664035544340819149896485117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7780588525439560340624237719363477259878556640731 + (35320139842017866828053712383069002223803493172 : Int) * 7) * (54464119678076922384369664035544340819149896485117 : Int) = (8027829504333685408420613706044960275445181092935 : Int) * 7 * 7780588525439560340624237719363477259878556640731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH4)) = N3.frac (8027829504333685408420613706044960275445181092935) (54464119678076922384369664035544340819149896485117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54464119678076922384369664035544340819149896485117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54464119678076922384369664035544340819149896485117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8027829504333685408420613706044960275445181092935 : Int) * 54464119678076922384369664035544340819149896485117 = (8027829504333685408420613706044960275445181092935 : Int) * 54464119678076922384369664035544340819149896485117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH4)) = q11EdgeS001G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 3 2 q11EdgeS001G009082P08LogH4 q11EdgeS001G009082P08LogH3 q11EdgeS001G009082P08LogH4_exact hBridge32
theorem q11EdgeS001G009082P08LogH2_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 2 4 = q11EdgeS001G009082P08LogH2 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH2 = N3.frac (47141742706475863891959952705629099794018593265606932129010794945826715488) (229028945928155696401171901981746430394535891196848921315855279717182509065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH3 = N3.frac (8027829504333685408420613706044960275445181092935) (54464119678076922384369664035544340819149896485117) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54464119678076922384369664035544340819149896485117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45805789185631139280234380396349286078907178239369784263171055943436501813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (8027829504333685408420613706044960275445181092935 : Int) * (45805789185631139280234380396349286078907178239369784263171055943436501813 : Int) = (267190704168944922345114461855962743022283005247429573167947800478042735 : Int) * 841026889930051271259289 * 54464119678076922384369664035544340819149896485117 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH3) = N3.frac (267190704168944922345114461855962743022283005247429573167947800478042735) (45805789185631139280234380396349286078907178239369784263171055943436501813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45805789185631139280234380396349286078907178239369784263171055943436501813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229028945928155696401171901981746430394535891196848921315855279717182509065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45805789185631139280234380396349286078907178239369784263171055943436501813 + (267190704168944922345114461855962743022283005247429573167947800478042735 : Int) * 5) * (229028945928155696401171901981746430394535891196848921315855279717182509065 : Int) = (47141742706475863891959952705629099794018593265606932129010794945826715488 : Int) * 5 * 45805789185631139280234380396349286078907178239369784263171055943436501813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH3)) = N3.frac (47141742706475863891959952705629099794018593265606932129010794945826715488) (229028945928155696401171901981746430394535891196848921315855279717182509065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229028945928155696401171901981746430394535891196848921315855279717182509065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229028945928155696401171901981746430394535891196848921315855279717182509065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47141742706475863891959952705629099794018593265606932129010794945826715488 : Int) * 229028945928155696401171901981746430394535891196848921315855279717182509065 = (47141742706475863891959952705629099794018593265606932129010794945826715488 : Int) * 229028945928155696401171901981746430394535891196848921315855279717182509065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH3)) = q11EdgeS001G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 2 3 q11EdgeS001G009082P08LogH3 q11EdgeS001G009082P08LogH2 q11EdgeS001G009082P08LogH3_exact hBridge32
theorem q11EdgeS001G009082P08LogH1_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 1 5 = q11EdgeS001G009082P08LogH1 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH1 = N3.frac (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369) (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH2 = N3.frac (47141742706475863891959952705629099794018593265606932129010794945826715488) (229028945928155696401171901981746430394535891196848921315855279717182509065) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229028945928155696401171901981746430394535891196848921315855279717182509065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (47141742706475863891959952705629099794018593265606932129010794945826715488 : Int) * (192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785 : Int) = (1569021293077395927473190179482172495176245817691071889501137587856718761008317727476751518226528 : Int) * 841026889930051271259289 * 229028945928155696401171901981746430394535891196848921315855279717182509065 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH2) = N3.frac (1569021293077395927473190179482172495176245817691071889501137587856718761008317727476751518226528) (192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785 + (1569021293077395927473190179482172495176245817691071889501137587856718761008317727476751518226528 : Int) * 3) * (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 : Int) = (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369 : Int) * 3 * 192619502097914665167562267162486750833345710853224522150595419432096760756244161502460807207954785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH2)) = N3.frac (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369) (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369 : Int) * 577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 = (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369 : Int) * 577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH2)) = q11EdgeS001G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 1 4 q11EdgeS001G009082P08LogH2 q11EdgeS001G009082P08LogH1 q11EdgeS001G009082P08LogH2_exact hBridge32
theorem q11EdgeS001G009082P08LogH0_exact : hsum (q11EdgeS001G009082P08LogY ^ 2) 0 6 = q11EdgeS001G009082P08LogH0 := by
  have hBridge1 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt2 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge6 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge8 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P08LogH0 = N3.frac (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828) (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P08LogH1 = N3.frac (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369) (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355) := rfl
  have hInt19 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33283056649958326269081 : Int) * (197326565977146852949981837700933268318874448306297737819098832195666917039269114684891061762634369 : Int) * (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) = (2189210424653039325963254400806027507618820901532302719450750885566084783238951620531377103494201018360426538485904214963 : Int) * 841026889930051271259289 * 577858506293743995502686801487460252500037132559673566451786258296290282268732484507382421623864355 := rfl
  have hBridge23 : ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH1) = N3.frac (2189210424653039325963254400806027507618820901532302719450750885566084783238951620531377103494201018360426538485904214963) (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 + (2189210424653039325963254400806027507618820901532302719450750885566084783238951620531377103494201018360426538485904214963 : Int) * 1) * (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) = (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828 : Int) * 1 * 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH1)) = N3.frac (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828) (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828 : Int) * 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 = (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828 : Int) * 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P08LogY ^ 2) * q11EdgeS001G009082P08LogH1)) = q11EdgeS001G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 0 5 q11EdgeS001G009082P08LogH1 q11EdgeS001G009082P08LogH0 q11EdgeS001G009082P08LogH1_exact hBridge32
theorem q11EdgeS001G009082P08LogP0_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P08LogP0 := by
  have hBridge1 : q11EdgeS001G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P08LogP1_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P08LogP1 := by
  have hBridge1 : q11EdgeS001G009082P08LogP1 = N3.frac (33283056649958326269081) (841026889930051271259289) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33283056649958326269081 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 1 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP0 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33283056649958326269081 : Int) * 841026889930051271259289 = (33283056649958326269081 : Int) * 841026889930051271259289 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP0 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 0 q11EdgeS001G009082P08LogP0 q11EdgeS001G009082P08LogP1 q11EdgeS001G009082P08LogP0_exact hBridge19
theorem q11EdgeS001G009082P08LogP2_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P08LogP2 := by
  have hBridge1 : q11EdgeS001G009082P08LogP2 = N3.frac (1107761859964335164206013869577148709216584561) (707326229585414576420385247214861569079868785521) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP1 = N3.frac (33283056649958326269081) (841026889930051271259289) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707326229585414576420385247214861569079868785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33283056649958326269081 : Int) * (33283056649958326269081 : Int) * (707326229585414576420385247214861569079868785521 : Int) = (1107761859964335164206013869577148709216584561 : Int) * 841026889930051271259289 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP1 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (1107761859964335164206013869577148709216584561) (707326229585414576420385247214861569079868785521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707326229585414576420385247214861569079868785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707326229585414576420385247214861569079868785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1107761859964335164206013869577148709216584561 : Int) * 707326229585414576420385247214861569079868785521 = (1107761859964335164206013869577148709216584561 : Int) * 707326229585414576420385247214861569079868785521 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP1 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 1 q11EdgeS001G009082P08LogP1 q11EdgeS001G009082P08LogP2 q11EdgeS001G009082P08LogP1_exact hBridge19
theorem q11EdgeS001G009082P08LogP3_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P08LogP3 := by
  have hBridge1 : q11EdgeS001G009082P08LogP3 = N3.frac (36869700739856169680181327229252100932047621007659240529712676258441) (594880379034170640003043901251289429596197119991815380041182544719954569) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP2 = N3.frac (1107761859964335164206013869577148709216584561) (707326229585414576420385247214861569079868785521) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (707326229585414576420385247214861569079868785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594880379034170640003043901251289429596197119991815380041182544719954569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1107761859964335164206013869577148709216584561 : Int) * (33283056649958326269081 : Int) * (594880379034170640003043901251289429596197119991815380041182544719954569 : Int) = (36869700739856169680181327229252100932047621007659240529712676258441 : Int) * 707326229585414576420385247214861569079868785521 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP2 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (36869700739856169680181327229252100932047621007659240529712676258441) (594880379034170640003043901251289429596197119991815380041182544719954569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594880379034170640003043901251289429596197119991815380041182544719954569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594880379034170640003043901251289429596197119991815380041182544719954569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36869700739856169680181327229252100932047621007659240529712676258441 : Int) * 594880379034170640003043901251289429596197119991815380041182544719954569 = (36869700739856169680181327229252100932047621007659240529712676258441 : Int) * 594880379034170640003043901251289429596197119991815380041182544719954569 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP2 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 2 q11EdgeS001G009082P08LogP2 q11EdgeS001G009082P08LogP3 q11EdgeS001G009082P08LogP2_exact hBridge19
theorem q11EdgeS001G009082P08LogP4_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P08LogP4 := by
  have hBridge1 : q11EdgeS001G009082P08LogP4 = N3.frac (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721) (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP3 = N3.frac (36869700739856169680181327229252100932047621007659240529712676258441) (594880379034170640003043901251289429596197119991815380041182544719954569) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (594880379034170640003043901251289429596197119991815380041182544719954569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36869700739856169680181327229252100932047621007659240529712676258441 : Int) * (33283056649958326269081 : Int) * (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 : Int) = (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721 : Int) * 594880379034170640003043901251289429596197119991815380041182544719954569 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP3 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721) (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721 : Int) * 500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 = (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721 : Int) * 500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP3 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 3 q11EdgeS001G009082P08LogP3 q11EdgeS001G009082P08LogP4 q11EdgeS001G009082P08LogP3_exact hBridge19
theorem q11EdgeS001G009082P08LogP5_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P08LogP5 := by
  have hBridge1 : q11EdgeS001G009082P08LogP5 = N3.frac (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401) (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP4 = N3.frac (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721) (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1227136338391643310329790675209371329534778630615795004784835729304922698587872370063562721 : Int) * (33283056649958326269081 : Int) * (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 : Int) = (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401 : Int) * 500310395059518610824837057564900651515183664553829927663884206317134443522712107798599499241441 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP4 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401) (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401 : Int) * 420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 = (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401 : Int) * 420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP4 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 4 q11EdgeS001G009082P08LogP4 q11EdgeS001G009082P08LogP5 q11EdgeS001G009082P08LogP4_exact hBridge19
theorem q11EdgeS001G009082P08LogP6_exact : (q11EdgeS001G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P08LogP6 := by
  have hBridge1 : q11EdgeS001G009082P08LogP6 = N3.frac (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481) (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761) := rfl
  have hBridge2 : q11EdgeS001G009082P08LogP5 = N3.frac (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401) (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449) := rfl
  have hBridge3 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hInt4 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge8 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge10 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge9.trans hBridge8
  have hInt11 : (420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40842848267911494834732892953082346462043584643220743886936194703099139739296360624352275809444400946238566529401 : Int) * (33283056649958326269081 : Int) * (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 : Int) = (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481 : Int) * 420774495556582226048956821126103895376185245412697325145699201035265303426770755112428361355723960115505803480324995449 * 841026889930051271259289 := rfl
  have hBridge15 : (q11EdgeS001G009082P08LogP5 * (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481) (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481 : Int) * 353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 = (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481 : Int) * 353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 := rfl
  have hBridge19 : (q11EdgeS001G009082P08LogP5 * (q11EdgeS001G009082P08LogY ^ 2)) = q11EdgeS001G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08LogY ^ 2) 5 q11EdgeS001G009082P08LogP5 q11EdgeS001G009082P08LogP6 q11EdgeS001G009082P08LogP5_exact hBridge19
def q11EdgeS001G009082P08LogPositive : QI := ⟨((159376770881 : Rat) / 549755813888), ((318753545263 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P08LogPositive_exact : logPos q11EdgeS001G009082P08LogArgument q11EdgeS001G009082P08LogK = q11EdgeS001G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P08LogArgument q11EdgeS001G009082P08LogK q11EdgeS001G009082P08LogDown q11EdgeS001G009082P08LogUp q11EdgeS001G009082P08LogY q11EdgeS001G009082P08LogH0 q11EdgeS001G009082P08LogP6 q11EdgeS001G009082P08LogPositive
    q11EdgeS001G009082P08LogDown_exact q11EdgeS001G009082P08LogUp_exact q11EdgeS001G009082P08LogY_exact q11EdgeS001G009082P08LogH0_exact q11EdgeS001G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08LogDown = N3.frac (367319368379) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P08LogUp = N3.frac (734638736759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P08LogY = N3.frac (-182436445509) (917075182267) := rfl
  have hBridge7 : q11EdgeS001G009082P08LogH0 = N3.frac (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828) (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865) := rfl
  have hBridge8 : q11EdgeS001G009082P08LogP6 = N3.frac (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481) (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367319368379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367319368378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917075182267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917075182266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182436445509 : Int) * 1 < (0 : Int) * 917075182267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182436445508 rfl
  have hBridge16 : q11EdgeS001G009082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P08LogY) = N3.frac (182436445509) (917075182267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182436445509) (917075182267))
  have hInt18 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182436445509 : Int) * (164187391213937196354811630534356027227450140385420772900544943284143226602545692338816296225447925662830160878411027462828 : Int) * (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) = (-29953764050466318684132825463940483913686427885439217093306931421863091263826766401053137991895132869303997351815936986226922945039452 : Int) * 917075182267 * 161998180789284157028848376133549999719831319483888470181094192398577141819306740718284919121953724644469734339925123247865 := rfl
  have hBridge22 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0) = N3.frac (-29953764050466318684132825463940483913686427885439217093306931421863091263826766401053137991895132869303997351815936986226922945039452) (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29953764050466318684132825463940483913686427885439217093306931421863091263826766401053137991895132869303997351815936986226922945039452 : Int) * (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) = (-59907528100932637368265650927880967827372855770878434186613862843726182527653532802106275983790265738607994703631873972453845890078904 : Int) * 1 * 148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) = N3.frac (-59907528100932637368265650927880967827372855770878434186613862843726182527653532802106275983790265738607994703631873972453845890078904) (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324537009836005684796929264233456478846942345105143362661887907182280297072882436361300831751760416713666379215888881368059320147020518670389275646865030187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182436445509 : Int) * (1359374832646550585901914774917975812454958517451277721250766781340415405371888255154270348979107358138223755328922678559923463023750481 : Int) * (324537009836005684796929264233456478846942345105143362661887907182280297072882436361300831751760416713666379215888881368059320147020518670389275646865030187 : Int) = (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 917075182267 * 353882665359838527552534266898228884341475106002780816021630633664345436276894258899888171464540052216388716180646892860553497950021653423975761 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) = N3.frac (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829) (324537009836005684796929264233456478846942345105143362661887907182280297072882436361300831751760416713666379215888881368059320147020518670389275646865030187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917075182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182436445509 : Int) * (-182436445509 : Int) * (841026889930051271259289 : Int) = (33283056649958326269081 : Int) * 917075182267 * 917075182267 := rfl
  have hBridge37 : (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) = N3.frac (33283056649958326269081) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P08LogY ^ 2) = (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogY) := pow_two q11EdgeS001G009082P08LogY
  have hBridge39 : (q11EdgeS001G009082P08LogY ^ 2) = N3.frac (33283056649958326269081) (841026889930051271259289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841026889930051271259289 - (33283056649958326269081 : Int) * 1) * (841026889930051271259289 : Int) = (807743833280092944990208 : Int) * 1 * 841026889930051271259289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2)) = N3.frac (807743833280092944990208) (841026889930051271259289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324537009836005684796929264233456478846942345105143362661887907182280297072882436361300831751760416713666379215888881368059320147020518670389275646865030187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841026889930051271259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311693682455262562336384839942004988040258600246167308860275536484408023188438789751744427801178718049085239150393232857186277755372084428491160080470769664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807743833280092944990208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 841026889930051271259289 * (311693682455262562336384839942004988040258600246167308860275536484408023188438789751744427801178718049085239150393232857186277755372084428491160080470769664 : Int) = (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 324537009836005684796929264233456478846942345105143362661887907182280297072882436361300831751760416713666379215888881368059320147020518670389275646865030187 * (807743833280092944990208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))) = N3.frac (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829) (311693682455262562336384839942004988040258600246167308860275536484408023188438789751744427801178718049085239150393232857186277755372084428491160080470769664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311693682455262562336384839942004988040258600246167308860275536484408023188438789751744427801178718049085239150393232857186277755372084428491160080470769664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * (155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 : Int) = (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 1 * 311693682455262562336384839942004988040258600246167308860275536484408023188438789751744427801178718049085239150393232857186277755372084428491160080470769664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2)))) = N3.frac (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829) (155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G009082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G009082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G009082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734638736759 : Int) * 549755813888 - (367319368379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734638736758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367319368379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734638736758 : Int) = (1 : Int) * 1099511627776 * (367319368379 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) / q11EdgeS001G009082P08LogDown) = N3.frac (1) (734638736758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59907528100932637368265650927880967827372855770878434186613862843726182527653532802106275983790265738607994703631873972453845890078904 : Int) * 155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 - (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955) * (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) = (-24194968290770920021992839072685490327564807525034241866001184483293904748721290723586169953321245783357893761632001273436530081986699715154622157299394020181 : Int) * 148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 * 155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) = N3.frac (-24194968290770920021992839072685490327564807525034241866001184483293904748721290723586169953321245783357893761632001273436530081986699715154622157299394020181) (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24194968290770920021992839072685490327564807525034241866001184483293904748721290723586169953321245783357893761632001273436530081986699715154622157299394020181 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) * (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Int) = (1658876339791289929813999675841309590006984792184005201254084172989931348137981073221307492215294093906815179327391231172311344441495050186504198612428647171628858305695419 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogK : Rat) * L2.lo)) = N3.frac (1658876339791289929813999675841309590006984792184005201254084172989931348137981073221307492215294093906815179327391231172311344441495050186504198612428647171628858305695419) (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59907528100932637368265650927880967827372855770878434186613862843726182527653532802106275983790265738607994703631873972453845890078904 : Int) * 155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 + (247999512582428420221706698453085294253519043085855453555391205228478013081552637541889130910181333322445005829114350618771799453143030999769039829 : Int) * 148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955) * (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) = (-24194968099811295333522955501971332518689130949824578689892485245642676722793220650790639046066614982518267103349346785018480105532414136234488287477233351851 : Int) * 148564511174255186227686573719782338726822106250182127161226750991420298245400637223802852703403065629466611393351901337668233893609955 * 155846841227631281168192419971002494020129300123083654430137768242204011594219394875872213900589359024542619575196616428593138877686042214245580040235384832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) = N3.frac (-24194968099811295333522955501971332518689130949824578689892485245642676722793220650790639046066614982518267103349346785018480105532414136234488287477233351851) (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734638736758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24194968099811295333522955501971332518689130949824578689892485245642676722793220650790639046066614982518267103349346785018480105532414136234488287477233351851 : Int) * 734638736758 + (1 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) * (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) = (-24194968099729621129767479971474525677874441898551606501175125958576925399305414473823655120397009416423851569936905089036606517300132060398183199463789296811 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 * 734638736758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) / q11EdgeS001G009082P08LogDown)) = N3.frac (-24194968099729621129767479971474525677874441898551606501175125958576925399305414473823655120397009416423851569936905089036606517300132060398183199463789296811) (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24194968099729621129767479971474525677874441898551606501175125958576925399305414473823655120397009416423851569936905089036606517300132060398183199463789296811 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320) * (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Int) = (1658876358010407942460232293704354585595298820749552317059119602492834958021430560004884779640145590981061871417122742061781680709254216148861463732316366289984089430143301 : Int) * 60001033872638043249754081688835960197749780547387206955603040773248544463774467027210802351726903224448908536450697325008358467909126252484548315490623160320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) / q11EdgeS001G009082P08LogDown)) + ((q11EdgeS001G009082P08LogK : Rat) * L2.hi)) = N3.frac (1658876358010407942460232293704354585595298820749552317059119602492834958021430560004884779640145590981061871417122742061781680709254216148861463732316366289984089430143301) (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318753541762 : Int) * 5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 ≤ (1658876339791289929813999675841309590006984792184005201254084172989931348137981073221307492215294093906815179327391231172311344441495050186504198612428647171628858305695419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345622567614292326087752135920345756203586728857354273293824926800354343650775929488432873751250817576274014673817830668245697182825581607387374695640441031627556356358144 rfl
  have hInt115 : (1658876339791289929813999675841309590006984792184005201254084172989931348137981073221307492215294093906815179327391231172311344441495050186504198612428647171628858305695419 : Int) * 1099511627776 < ((318753541762 : Int)+1) * 5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5376521928601341376166932473381789730184598824444190579497297583465810861711016351396386381288622613100082161364037062540101477262243374051005370845991558968372443643641855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogK : Rat) * L2.lo))) = N3.frac (318753541762) 1099511627776 := root129_rdn_cert (318753541762 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318753545263 : Int)-1) * 5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 < (1658876358010407942460232293704354585595298820749552317059119602492834958021430560004884779640145590981061871417122742061781680709254216148861463732316366289984089430143301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971988540597713335233997313684039709115021784266851254453881616600162432660654753422125057369725398893814475063090649683104294657050891260111817158276214478017123451928575 rfl
  have hInt119 : (1658876358010407942460232293704354585595298820749552317059119602492834958021430560004884779640145590981061871417122742061781680709254216148861463732316366289984089430143301 : Int) * 1099511627776 ≤ (318753545263 : Int) * 5722144496215633702254684609302135486388185553301544852791122510266165205361792280884819255039873430676356176037854893208347174445068955658392745541632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750155955617920367020687295618095777273163769034693598337240893666002772701137527462694197670148031782541700974764243525242879788018064398280928383355785521982876548071424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) / q11EdgeS001G009082P08LogDown)) + ((q11EdgeS001G009082P08LogK : Rat) * L2.hi))) = N3.frac (318753545263) 1099511627776 := root129_rup_cert (318753545263 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P08LogPositive.lo = N3.frac (159376770881) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G009082P08LogPositive.hi = N3.frac (318753545263) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318753541762 : Int) * 549755813888 = (159376770881 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogK : Rat) * L2.lo))) = q11EdgeS001G009082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318753545263 : Int) * 1099511627776 = (318753545263 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P08LogY * q11EdgeS001G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P08LogY) * q11EdgeS001G009082P08LogP6) / ((1 : Rat) - (q11EdgeS001G009082P08LogY ^ 2))))) + ((q11EdgeS001G009082P08LogUp - q11EdgeS001G009082P08LogDown) / q11EdgeS001G009082P08LogDown)) + ((q11EdgeS001G009082P08LogK : Rat) * L2.hi))) = q11EdgeS001G009082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P08LogValue : QI := ⟨((159376770881 : Rat) / 549755813888), ((318753545263 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P08LogValue_exact : logI q11EdgeS001G009082P08LogArgument = q11EdgeS001G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P08LogArgument q11EdgeS001G009082P08LogK q11EdgeS001G009082P08LogPositive q11EdgeS001G009082P08LogValue q11EdgeS001G009082P08LogK_exact q11EdgeS001G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08LogArgument = N3.frac (33503972525594026628162874156304430588801441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (33503972525594026628162874156304430588801441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33503972525594026628162874156304430588801440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P08LogPositive.lo = N3.frac (159376770881) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082P08LogPositive.hi = N3.frac (318753545263) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082P08LogValue.lo = N3.frac (159376770881) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082P08LogValue.hi = N3.frac (318753545263) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159376770881 : Int) * 549755813888 = (159376770881 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082P08LogPositive.lo = q11EdgeS001G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318753545263 : Int) * 1099511627776 = (318753545263 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082P08LogPositive.hi = q11EdgeS001G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P08AtanMagnitude : Rat := ((5771898920100211684271 : Rat) / 434919971650000000000)
def q11EdgeS001G009082P08AtanReduced : Rat := ((434919971650000000000 : Rat) / 5771898920100211684271)
def q11EdgeS001G009082P08AtanRatio : Rat := ((434919971650000000000 : Rat) / 5771898920100211684271)
def q11EdgeS001G009082P08AtanDown : Rat := ((82849608525 : Rat) / 1099511627776)
def q11EdgeS001G009082P08AtanUp : Rat := ((41424804263 : Rat) / 549755813888)
def q11EdgeS001G009082P08AtanIndex : Nat := 0
theorem q11EdgeS001G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P08AtanArgument = q11EdgeS001G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P08AtanArgument = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (5771898920100211684271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771898920100211684271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P08AtanMagnitude = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5771898920100211684271 : Int) * 434919971650000000000 = (5771898920100211684271 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P08AtanArgument = q11EdgeS001G009082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P08AtanMagnitude = q11EdgeS001G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P08AtanMagnitude = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (5771898920100211684271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5336978948450211684270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (5771898920100211684271 : Int) = (434919971650000000000 : Int) * 1 * (5771898920100211684271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P08AtanMagnitude) = N3.frac (434919971650000000000) (5771898920100211684271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P08AtanReduced = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hInt14 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 5771898920100211684271 = (434919971650000000000 : Int) * 5771898920100211684271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P08AtanMagnitude) = q11EdgeS001G009082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P08AtanIndex_exact : atIdx q11EdgeS001G009082P08AtanReduced = q11EdgeS001G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P08AtanReduced = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5771898920100211684271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5771898920100211684270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 5771898920100211684271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292539146900211684270 rfl
  have hBridge13 : q11EdgeS001G009082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P08AtanIndex]
theorem q11EdgeS001G009082P08AtanRatio_exact : (q11EdgeS001G009082P08AtanReduced - (q11EdgeS001G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P08AtanReduced * ((q11EdgeS001G009082P08AtanIndex : Rat) / 4)) = q11EdgeS001G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P08AtanReduced = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 5771898920100211684271) * (5771898920100211684271 : Int) = (434919971650000000000 : Int) * 5771898920100211684271 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P08AtanReduced - ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (5771898920100211684271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5771898920100211684271 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P08AtanReduced * ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P08AtanReduced * ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (5771898920100211684271 : Int) = (434919971650000000000 : Int) * 5771898920100211684271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P08AtanReduced - ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P08AtanReduced * ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (5771898920100211684271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P08AtanRatio = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hInt35 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5771898920100211684271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 5771898920100211684271 = (434919971650000000000 : Int) * 5771898920100211684271 := rfl
  have hBridge38 : ((q11EdgeS001G009082P08AtanReduced - ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P08AtanReduced * ((q11EdgeS001G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P08AtanDown_exact : rdn q11EdgeS001G009082P08AtanRatio = q11EdgeS001G009082P08AtanDown := by
  have hBridge1 : q11EdgeS001G009082P08AtanRatio = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hInt2 : 0 < (5771898920100211684271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82849608525 : Int) * 5771898920100211684271 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5010480738916749989725 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((82849608525 : Int)+1) * 5771898920100211684271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761418181183461694545 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P08AtanRatio) = N3.frac (82849608525) 1099511627776 := root129_rdn_cert (82849608525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82849608525 : Int) * 1099511627776 = (82849608525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P08AtanRatio) = q11EdgeS001G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P08AtanUp_exact : rup q11EdgeS001G009082P08AtanRatio = q11EdgeS001G009082P08AtanUp := by
  have hBridge1 : q11EdgeS001G009082P08AtanRatio = N3.frac (434919971650000000000) (5771898920100211684271) := rfl
  have hInt2 : 0 < (5771898920100211684271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82849608526 : Int)-1) * 5771898920100211684271 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010480738916749989724 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (82849608526 : Int) * 5771898920100211684271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 761418181183461694546 rfl
  have hBridge5 : (rup q11EdgeS001G009082P08AtanRatio) = N3.frac (82849608526) 1099511627776 := root129_rup_cert (82849608526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P08AtanUp = N3.frac (41424804263) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82849608526 : Int) * 549755813888 = (41424804263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P08AtanRatio) = q11EdgeS001G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P08AtanH0 : Rat := ((198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G009082P08AtanH1 : Rat := ((163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G009082P08AtanH2 : Rat := ((135497898512687563453014754379776874425912612913967430738853063372306125877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G009082P08AtanH3 : Rat := ((16005852649820755109383573308856735604580393477111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G009082P08AtanH4 : Rat := ((13236407497066209147687311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P08AtanP1 : Rat := ((6864057632745752675625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082P08AtanP2 : Rat := ((47115287185655226113972550293201846469140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082P08AtanP3 : Rat := ((323402046625704907209841646671815372551957114765052080088134765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082P08AtanP4 : Rat := ((2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082P08AtanP5 : Rat := ((15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082P08AtanP6 : Rat := ((104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082P08AtanH6_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 6 0 = q11EdgeS001G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P08AtanH5_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 5 1 = q11EdgeS001G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6864057632745752675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH6)) = q11EdgeS001G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 5 0 q11EdgeS001G009082P08AtanH6 q11EdgeS001G009082P08AtanH5 q11EdgeS001G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_edf84d8400ccdc00 : q11EdgeS001G009082P08AtanH4 = N3.frac (13236407497066209147687311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanH4_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 4 2 = q11EdgeS001G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH4 = N3.frac (13236407497066209147687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edf84d8400ccdc00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6864057632745752675625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6864057632745752675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH5) = N3.frac (-6864057632745752675625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6864057632745752675625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236407497066209147687311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH5)) = N3.frac (13236407497066209147687311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236407497066209147687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236407497066209147687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH5)) = q11EdgeS001G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 4 1 q11EdgeS001G009082P08AtanH5 q11EdgeS001G009082P08AtanH4 q11EdgeS001G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4ad13dfb41c8376 : q11EdgeS001G009082P08AtanH3 = N3.frac (16005852649820755109383573308856735604580393477111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanH3_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 3 3 = q11EdgeS001G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH3 = N3.frac (16005852649820755109383573308856735604580393477111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4ad13dfb41c8376
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH4 = N3.frac (13236407497066209147687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edf84d8400ccdc00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6864057632745752675625 : Int) * (13236407497066209147687311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10095051545596712979565693003196801662123499375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH4) = N3.frac (-10095051545596712979565693003196801662123499375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10095051545596712979565693003196801662123499375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16005852649820755109383573308856735604580393477111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH4)) = N3.frac (16005852649820755109383573308856735604580393477111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16005852649820755109383573308856735604580393477111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16005852649820755109383573308856735604580393477111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH4)) = q11EdgeS001G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 3 2 q11EdgeS001G009082P08AtanH4 q11EdgeS001G009082P08AtanH3 q11EdgeS001G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c341f70c920026d9 : q11EdgeS001G009082P08AtanH2 = N3.frac (135497898512687563453014754379776874425912612913967430738853063372306125877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanH2_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 2 4 = q11EdgeS001G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH2 = N3.frac (135497898512687563453014754379776874425912612913967430738853063372306125877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c341f70c920026d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH3 = N3.frac (16005852649820755109383573308856735604580393477111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4ad13dfb41c8376
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6864057632745752675625 : Int) * (16005852649820755109383573308856735604580393477111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-109865095049605984979830635485570258560729429091045807302122825445119375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH3) = N3.frac (-109865095049605984979830635485570258560729429091045807302122825445119375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-109865095049605984979830635485570258560729429091045807302122825445119375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135497898512687563453014754379776874425912612913967430738853063372306125877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH3)) = N3.frac (135497898512687563453014754379776874425912612913967430738853063372306125877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135497898512687563453014754379776874425912612913967430738853063372306125877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135497898512687563453014754379776874425912612913967430738853063372306125877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH3)) = q11EdgeS001G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 2 3 q11EdgeS001G009082P08AtanH3 q11EdgeS001G009082P08AtanH2 q11EdgeS001G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f009ccc051bc953 : q11EdgeS001G009082P08AtanH1 = N3.frac (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanH1_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 1 5 = q11EdgeS001G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH1 = N3.frac (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f009ccc051bc953
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH2 = N3.frac (135497898512687563453014754379776874425912612913967430738853063372306125877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c341f70c920026d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6864057632745752675625 : Int) * (135497898512687563453014754379776874425912612913967430738853063372306125877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-186013076901404487821710331332772119682322376146160773855096381594972812683999904432670159929625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH2) = N3.frac (-186013076901404487821710331332772119682322376146160773855096381594972812683999904432670159929625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-186013076901404487821710331332772119682322376146160773855096381594972812683999904432670159929625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH2)) = N3.frac (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH2)) = q11EdgeS001G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 1 4 q11EdgeS001G009082P08AtanH2 q11EdgeS001G009082P08AtanH1 q11EdgeS001G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3815b0913105fdc1 : q11EdgeS001G009082P08AtanH0 = N3.frac (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanH0_exact : hsum (-q11EdgeS001G009082P08AtanDown ^ 2) 0 6 = q11EdgeS001G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge8 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (-6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P08AtanH0 = N3.frac (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3815b0913105fdc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P08AtanH1 = N3.frac (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f009ccc051bc953
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6864057632745752675625 : Int) * (163912962535205862880951540381057196465361281093023780964356914657526000447057322638470070214327477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-375036007198582800726463694559469439903908387151357217897763536400962373823459674258158268924539444555990265727568549375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH1) = N3.frac (-375036007198582800726463694559469439903908387151357217897763536400962373823459674258158268924539444555990265727568549375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-375036007198582800726463694559469439903908387151357217897763536400962373823459674258158268924539444555990265727568549375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH1)) = N3.frac (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P08AtanDown ^ 2)) * q11EdgeS001G009082P08AtanH1)) = q11EdgeS001G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P08AtanDown ^ 2) 0 5 q11EdgeS001G009082P08AtanH1 q11EdgeS001G009082P08AtanH0 q11EdgeS001G009082P08AtanH1_exact hBridge33
theorem q11EdgeS001G009082P08AtanP0_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c05faf486d5d80aa : q11EdgeS001G009082P08AtanP1 = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP1_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP1 = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c05faf486d5d80aa
  have hBridge2 : q11EdgeS001G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP0 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6864057632745752675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6864057632745752675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP0 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 0 q11EdgeS001G009082P08AtanP0 q11EdgeS001G009082P08AtanP1 q11EdgeS001G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_163d493599866545 : q11EdgeS001G009082P08AtanP2 = N3.frac (47115287185655226113972550293201846469140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP2_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP2 = N3.frac (47115287185655226113972550293201846469140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_163d493599866545
  have hBridge2 : q11EdgeS001G009082P08AtanP1 = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c05faf486d5d80aa
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6864057632745752675625 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47115287185655226113972550293201846469140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP1 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (47115287185655226113972550293201846469140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47115287185655226113972550293201846469140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47115287185655226113972550293201846469140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP1 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 1 q11EdgeS001G009082P08AtanP1 q11EdgeS001G009082P08AtanP2 q11EdgeS001G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2d05c9b73cfc37c : q11EdgeS001G009082P08AtanP3 = N3.frac (323402046625704907209841646671815372551957114765052080088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP3_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP3 = N3.frac (323402046625704907209841646671815372551957114765052080088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2d05c9b73cfc37c
  have hBridge2 : q11EdgeS001G009082P08AtanP2 = N3.frac (47115287185655226113972550293201846469140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_163d493599866545
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47115287185655226113972550293201846469140625 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (323402046625704907209841646671815372551957114765052080088134765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP2 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (323402046625704907209841646671815372551957114765052080088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323402046625704907209841646671815372551957114765052080088134765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (323402046625704907209841646671815372551957114765052080088134765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP2 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 2 q11EdgeS001G009082P08AtanP2 q11EdgeS001G009082P08AtanP3 q11EdgeS001G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0740bc98b22528e : q11EdgeS001G009082P08AtanP4 = N3.frac (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP4_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP4 = N3.frac (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0740bc98b22528e
  have hBridge2 : q11EdgeS001G009082P08AtanP3 = N3.frac (323402046625704907209841646671815372551957114765052080088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2d05c9b73cfc37c
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323402046625704907209841646671815372551957114765052080088134765625 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP3 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP3 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 3 q11EdgeS001G009082P08AtanP3 q11EdgeS001G009082P08AtanP4 q11EdgeS001G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e834751f8a616f6a : q11EdgeS001G009082P08AtanP5 = N3.frac (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP5_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP5 = N3.frac (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e834751f8a616f6a
  have hBridge2 : q11EdgeS001G009082P08AtanP4 = N3.frac (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0740bc98b22528e
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2219850286586767557287285817802553468598246740496383819872729452601010787280426025390625 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP4 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP4 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 4 q11EdgeS001G009082P08AtanP4 q11EdgeS001G009082P08AtanP5 q11EdgeS001G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6c91277fea16d7a : q11EdgeS001G009082P08AtanP6 = N3.frac (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanP6_exact : (q11EdgeS001G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P08AtanP6 = N3.frac (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6c91277fea16d7a
  have hBridge2 : q11EdgeS001G009082P08AtanP5 = N3.frac (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e834751f8a616f6a
  have hBridge3 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82849608525 : Int) * (82849608525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6864057632745752675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P08AtanDown ^ 2) = (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanDown) := pow_two q11EdgeS001G009082P08AtanDown
  have hBridge10 : (q11EdgeS001G009082P08AtanDown ^ 2) = N3.frac (6864057632745752675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15237180303198748372516796388819917470640238388087593752107835142104196381595482193987810738124942779541015625 : Int) * (6864057632745752675625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P08AtanP5 * (q11EdgeS001G009082P08AtanDown ^ 2)) = N3.frac (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P08AtanP5 * (q11EdgeS001G009082P08AtanDown ^ 2)) = q11EdgeS001G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P08AtanDown ^ 2) 5 q11EdgeS001G009082P08AtanP5 q11EdgeS001G009082P08AtanP6 q11EdgeS001G009082P08AtanP5_exact hBridge19
def q11EdgeS001G009082P08AtanSeries : QI := ⟨((258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Rat) / (1001 * 2 ^ 520)), ((258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G009082P08AtanShifted : QI := ⟨((258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Rat) / (1001 * 2 ^ 520)), ((258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G009082P08AtanPositive : QI := ⟨((490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G009082P08AtanValue : QI := ⟨((1644415487229 : Rat) / 1099511627776), ((1644415487231 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d40b59d35b336fd : q11EdgeS001G009082P08AtanSeries.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_290cc0dac8a72f0f : q11EdgeS001G009082P08AtanSeries.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanSeries_exact : atser q11EdgeS001G009082P08AtanRatio = q11EdgeS001G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P08AtanRatio q11EdgeS001G009082P08AtanDown q11EdgeS001G009082P08AtanUp q11EdgeS001G009082P08AtanH0 q11EdgeS001G009082P08AtanP6 q11EdgeS001G009082P08AtanSeries
    q11EdgeS001G009082P08AtanDown_exact q11EdgeS001G009082P08AtanUp_exact q11EdgeS001G009082P08AtanH0_exact q11EdgeS001G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08AtanDown = N3.frac (82849608525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P08AtanUp = N3.frac (41424804263) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082P08AtanH0 = N3.frac (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3815b0913105fdc1
  have hBridge7 : q11EdgeS001G009082P08AtanP6 = N3.frac (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6c91277fea16d7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82849608525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82849608525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (82849608525 : Int) * (198458204605493378602779312549672444883483437660698853270063006917228904521473312312224533933646073576008553976173988440577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (16442184560139478481719877521708981675576242048510141771341136225176781817418666381302865208303155521675655528977347119589679675118925 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) = N3.frac (16442184560139478481719877521708981675576242048510141771341136225176781817418666381302865208303155521675655528977347119589679675118925) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82849608525 : Int) * (104588883761694610759312510645824909110174055524073665938375462061660564753067860434477411164576522002064584031205236911773681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) = N3.frac (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat)) = N3.frac (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((16442184560139478481719877521708981675576242048510141771341136225176781817418666381302865208303155521675655528977347119589679675118925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) - ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat))) = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((16442184560139478481719877521708981675576242048510141771341136225176781817418666381302865208303155521675655528977347119589679675118925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8665148075723127892011294505141488645471626594781116936256033806274567201222085529755789927940629195277100028752320262070329487323760986328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (258405958793081728572447906083867201342233176352653397719079418799448378609562550669223824506163775841907236189805238419329591083665868202851832093667463016025 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) + ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat))) = N3.frac (258405958793081728572447906083867201342233176352653397719079418799448378609562550669223824506163775841907236189805238419329591083665868202851832093667463016025) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41424804263 : Int) * 1099511627776 - (82849608525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082P08AtanUp - q11EdgeS001G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((258405958793081728572447906083867201342233176352653397719079418799448378609562550669223824506163775841907236189805238419329591083665868202851832093667463016025 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) + ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P08AtanUp - q11EdgeS001G009082P08AtanDown)) = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P08AtanSeries.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d40b59d35b336fd
  have hBridge52 : q11EdgeS001G009082P08AtanSeries.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_290cc0dac8a72f0f
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) - ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat))) = q11EdgeS001G009082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanH0) + ((q11EdgeS001G009082P08AtanDown * q11EdgeS001G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P08AtanUp - q11EdgeS001G009082P08AtanDown)) = q11EdgeS001G009082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7ff6d81f6f9b178 : q11EdgeS001G009082P08AtanShifted.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6f276c4e9edc4bc : q11EdgeS001G009082P08AtanShifted.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanShifted_exact : atanS q11EdgeS001G009082P08AtanReduced = q11EdgeS001G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P08AtanReduced q11EdgeS001G009082P08AtanRatio q11EdgeS001G009082P08AtanIndex q11EdgeS001G009082P08AtanSeries q11EdgeS001G009082P08AtanShifted
    q11EdgeS001G009082P08AtanIndex_exact q11EdgeS001G009082P08AtanRatio_exact q11EdgeS001G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08AtanSeries.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d40b59d35b336fd
  have hBridge5 : q11EdgeS001G009082P08AtanSeries.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_290cc0dac8a72f0f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P08AtanSeries.lo) = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P08AtanSeries.hi) = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P08AtanShifted.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7ff6d81f6f9b178
  have hBridge17 : q11EdgeS001G009082P08AtanShifted.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f276c4e9edc4bc
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P08AtanSeries.lo) = q11EdgeS001G009082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P08AtanSeries.hi) = q11EdgeS001G009082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ba89689f65b389d : q11EdgeS001G009082P08AtanPositive.lo = N3.frac (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc4f009529dde8f7 : q11EdgeS001G009082P08AtanPositive.hi = N3.frac (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P08AtanPositive_exact : atanP q11EdgeS001G009082P08AtanMagnitude = q11EdgeS001G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P08AtanMagnitude q11EdgeS001G009082P08AtanReduced q11EdgeS001G009082P08AtanShifted q11EdgeS001G009082P08AtanPositive
    q11EdgeS001G009082P08AtanReduced_exact q11EdgeS001G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08AtanMagnitude = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (5771898920100211684271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5336978948450211684270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P08AtanShifted.lo = N3.frac (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7ff6d81f6f9b178
  have hBridge24 : q11EdgeS001G009082P08AtanShifted.hi = N3.frac (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f276c4e9edc4bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (258405958796206598871314214307480180169256135824707744459887054921458394726147547779782409891904202251073791652936225177382119113184211626506799667259059482201 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P08AtanShifted.hi) = N3.frac (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (258405958793080394139644244722171831602879384563401995088583822507440195180356384385874836304992193450258333332909165745925163226345509372110784234475568484775 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P08AtanShifted.lo) = N3.frac (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P08AtanPositive.lo = N3.frac (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba89689f65b389d
  have hBridge46 : q11EdgeS001G009082P08AtanPositive.hi = N3.frac (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc4f009529dde8f7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P08AtanShifted.hi) = q11EdgeS001G009082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P08AtanShifted.lo) = q11EdgeS001G009082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P08AtanValue_exact : atanI q11EdgeS001G009082P08AtanArgument = q11EdgeS001G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P08AtanArgument q11EdgeS001G009082P08AtanMagnitude q11EdgeS001G009082P08AtanPositive q11EdgeS001G009082P08AtanValue
    q11EdgeS001G009082P08AtanMagnitude_exact q11EdgeS001G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08AtanArgument = N3.frac (5771898920100211684271) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (5771898920100211684271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771898920100211684271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P08AtanPositive.lo = N3.frac (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba89689f65b389d
  have hBridge10 : q11EdgeS001G009082P08AtanPositive.hi = N3.frac (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc4f009529dde8f7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644415487229 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227062294448801986725423663788074251882026555308516446220815197689432019145083886700120305269568045687107794814899798448444161209117589155171687801118160888901416527748661248 rfl
  have hInt13 : (490053664688094760765974714227229801635987691478523656469858964153427620544406334666712034982083387784802364287043927362782816861906583348471718815773484463168130306520562423 : Int) * 1099511627776 < ((1644415487229 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100604105401601814462896624864368423254859313500394339206462268256990973875024036243695030972254960443695962266268964659578486171125538689466497810578376711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P08AtanPositive.lo) = N3.frac (1644415487229) 1099511627776 := root129_rdn_cert (1644415487229 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644415487231 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227202221671320271660627897446678028280101568067398210137779912329303052091758519204153366335875932610371323976500265557861185746762678883791605396597170367319828135344603135 rfl
  have hInt17 : (490053664688392898883655180471906887453145337468037715145388443585784151814700601195844820340833220231020107571344001888166541065597673274393532132858062204654390387411076361 : Int) * 1099511627776 ≤ (1644415487231 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100464178179083529527692391205764646856784300741512575289497553617119940928349403739661969905947073520432433104668497550161461633480448960846580215099367232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G009082P08AtanPositive.hi) = N3.frac (1644415487231) 1099511627776 := root129_rup_cert (1644415487231 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P08AtanValue.lo = N3.frac (1644415487229) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P08AtanValue.hi = N3.frac (1644415487231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644415487229 : Int) * 1099511627776 = (1644415487229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P08AtanPositive.lo) = q11EdgeS001G009082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644415487231 : Int) * 1099511627776 = (1644415487231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P08AtanPositive.hi) = q11EdgeS001G009082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P08 : EV := ⟨⟨((-940877342819 : Rat) / 1099511627776), ((-7350604225 : Rat) / 8589934592)⟩, ⟨((159376770881 : Rat) / 1099511627776), ((318753545263 : Rat) / 2199023255552)⟩, ⟨((1644415487229 : Rat) / 1099511627776), ((1644415487231 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P08AtU_exact : edge q11EdgeS001G009082P08U q11EdgeS001G009082Y = q11EdgeS001G009082P08 := by
  refine q11Edge082_exact q11EdgeS001G009082P08U q11EdgeS001G009082Y q11EdgeS001G009082P08LogArgument q11EdgeS001G009082P08AtanArgument q11EdgeS001G009082P08LogValue q11EdgeS001G009082P08AtanValue q11EdgeS001G009082P08
    q11EdgeS001G009082P08LogArgument_exact q11EdgeS001G009082P08AtanArgument_exact q11EdgeS001G009082P08LogValue_exact q11EdgeS001G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P08U = N3.frac (5771898920100211684271) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (5771898920100211684271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771898920100211684271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P08LogValue.lo = N3.frac (159376770881) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082P08LogValue.hi = N3.frac (318753545263) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159376770881 : Int) * (1099511627776 : Int) = (159376770881 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) = N3.frac (159376770881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318753545263 : Int) * (2199023255552 : Int) = (318753545263 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) = N3.frac (318753545263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P08AtanValue.lo = N3.frac (1644415487229) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P08AtanValue.hi = N3.frac (1644415487231) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159376770881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940134856895 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940134856895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5771898920100211684271 : Int) * (-940134856895 : Int) * (1101098008979101226394089160704000 : Int) = (-1085272673052163510170264701479709 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1085272673052163510170264701479709) (1101098008979101226394089160704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1644415487229 : Int) * (8602328195149228331203821568 : Int) = (1117483026697590026652890625 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.lo) = N3.frac (1117483026697590026652890625) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1085272673052163510170264701479709 : Int) * 8602328195149228331203821568 + (1117483026697590026652890625 : Int) * 1101098008979101226394089160704000) * (1101098008979101226394089160704000 : Int) = (-942234845634871986758694701479709 : Int) * 1101098008979101226394089160704000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.lo)) = N3.frac (-942234845634871986758694701479709) (1101098008979101226394089160704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318753545263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880269710289 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880269710289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5771898920100211684271 : Int) * (-1880269710289 : Int) * (11010980089791012263940891607040000 : Int) = (-10852726710314216982431805908164319 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10852726710314216982431805908164319) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1644415487231 : Int) * (8602328195149228331203821568 : Int) = (1117483026698949151564296875 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.hi) = N3.frac (1117483026698949151564296875) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10852726710314216982431805908164319 : Int) * 8602328195149228331203821568 + (1117483026698949151564296875 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (-9422348436139562068429505908164319 : Int) * 11010980089791012263940891607040000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.hi)) = N3.frac (-9422348436139562068429505908164319) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1101098008979101226394089160704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-940877342819 : Int) * 1101098008979101226394089160704000 ≤ (-942234845634871986758694701479709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281978482059229105968152959778816 rfl
  have hInt80 : (-942234845634871986758694701479709 : Int) * 1099511627776 < ((-940877342819 : Int)+1) * 1101098008979101226394089160704000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819119526919872120425936200925183 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.lo))) = N3.frac (-940877342819) 1099511627776 := root129_rdn_cert (-940877342819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-940877340800 : Int)-1) * 11010980089791012263940891607040000 < (-9422348436139562068429505908164319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2865951355973294883615099066515455 rfl
  have hInt84 : (-9422348436139562068429505908164319 : Int) * 1099511627776 ≤ (-940877340800 : Int) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8145028733817717380325792540524544 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.hi))) = N3.frac (-940877340800) 1099511627776 := root129_rup_cert (-940877340800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P08.g.lo = N3.frac (-940877342819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-940877342819 : Int) * 1099511627776 = (-940877342819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.lo))) = q11EdgeS001G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P08.g.hi = N3.frac (-7350604225) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-940877340800 : Int) * 8589934592 = (-7350604225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P08AtanValue.hi))) = q11EdgeS001G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P08.l.lo = N3.frac (159376770881) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159376770881 : Int) * 1099511627776 = (159376770881 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.lo) = q11EdgeS001G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P08.l.hi = N3.frac (318753545263) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318753545263 : Int) * 2199023255552 = (318753545263 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P08LogValue.hi) = q11EdgeS001G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P08.a.lo = N3.frac (1644415487229) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644415487229 : Int) * 1099511627776 = (1644415487229 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P08AtanValue.lo = q11EdgeS001G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P08.a.hi = N3.frac (1644415487231) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644415487231 : Int) * 1099511627776 = (1644415487231 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P08AtanValue.hi = q11EdgeS001G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P08_exact : edge (q11EdgeS001G009082X - pinnedEdge 8) q11EdgeS001G009082Y = q11EdgeS001G009082P08 := by
  rw [q11EdgeS001G009082P08U_exact]
  exact q11EdgeS001G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
