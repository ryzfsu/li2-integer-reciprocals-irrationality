/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082F02U : Rat := ((383962671661404821461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082F02LogArgument : Rat := ((147540692784218600683695265013857286174521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082F02AtanArgument : Rat := ((383962671661404821461 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082F02U_exact : q11EdgeS001G037082X + frequencyEdge 2 = q11EdgeS001G037082F02U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 2 + (5 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (383962671661404821461 : Int) * 78401692340371445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G037082X + frequencyEdge 2) = N3.frac (383962671661404821461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082F02U = N3.frac (383962671661404821461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383962671661404821461 : Int) * 78401692340371445000 = (383962671661404821461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X + frequencyEdge 2) = q11EdgeS001G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082F02LogArgument_exact : q11EdgeS001G037082F02U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082F02LogArgument := by
  have hBridge1 : q11EdgeS001G037082F02U = N3.frac (383962671661404821461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383962671661404821461 : Int) * (383962671661404821461 : Int) * (6146825361834258508822600571388025000000 : Int) = (147427333229363765158343702513857286174521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082F02U * q11EdgeS001G037082F02U) = N3.frac (147427333229363765158343702513857286174521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02U ^ 2) = (q11EdgeS001G037082F02U * q11EdgeS001G037082F02U) := pow_two q11EdgeS001G037082F02U
  have hBridge8 : (q11EdgeS001G037082F02U ^ 2) = N3.frac (147427333229363765158343702513857286174521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((147427333229363765158343702513857286174521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082F02U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082F02LogArgument = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 = (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082F02U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082F02AtanArgument_exact : q11EdgeS001G037082F02U / q11EdgeS001G037082Y = q11EdgeS001G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G037082F02U = N3.frac (383962671661404821461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (383962671661404821461 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (383962671661404821461 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082F02U / q11EdgeS001G037082Y) = N3.frac (383962671661404821461) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082F02AtanArgument = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (383962671661404821461 : Int) * 10647044418750000000 = (383962671661404821461 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082F02U / q11EdgeS001G037082Y) = q11EdgeS001G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082F02LogK : Int := 5
def q11EdgeS001G037082F02LogDown : Rat := ((412364050081 : Rat) / 549755813888)
def q11EdgeS001G037082F02LogUp : Rat := ((824728100163 : Rat) / 1099511627776)
def q11EdgeS001G037082F02LogY : Rat := ((-137391763807 : Rat) / 962119863969)
theorem q11EdgeS001G037082F02LogK_exact : logRed q11EdgeS001G037082F02LogArgument = q11EdgeS001G037082F02LogK := by
  have hBridge1 : q11EdgeS001G037082F02LogArgument = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-123990562411215850783540591735998392119 : Int) * 147540692784218600683695265013857286174521 + (2976114075151911908638689775859563549937 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082F02LogArgument.num = (147540692784218600683695265013857286174521 : Int) ∧ q11EdgeS001G037082F02LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-123990562411215850783540591735998392119) (2976114075151911908638689775859563549937) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147540692784218600683695265013857286174521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147540692784218600683695265013857286174521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147540692784218600683695265013857286174521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98349205789348136141161609142208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147540692784218600683695265013857286174521 : Int) * 1 * (98349205789348136141161609142208400000000 : Int) = (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082F02LogArgument / pow2z (4 : Int)) = N3.frac (147540692784218600683695265013857286174521) (98349205789348136141161609142208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98349205789348136141161609142208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98349205789348136141161609142208399999999 rfl
  have hInt41 : (4 : Int) * 98349205789348136141161609142208400000000 < (147540692784218600683695265013857286174521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49225255195263257486439358472738258523562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147540692784218600683695265013857286174521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G037082F02LogDown_exact : rdn (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK) = q11EdgeS001G037082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogArgument = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147540692784218600683695265013857286174521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK) = N3.frac (147540692784218600683695265013857286174521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196698411578696272282323218284416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824728100162 : Int) * 196698411578696272282323218284416800000000 ≤ (147540692784218600683695265013857286174521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193611369714839826801239484149923127095296 rfl
  have hInt18 : (147540692784218600683695265013857286174521 : Int) * 1099511627776 < ((824728100162 : Int)+1) * 196698411578696272282323218284416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3087041863856445481083734134493672904703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK)) = N3.frac (824728100162) 1099511627776 := root129_rdn_cert (824728100162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F02LogDown = N3.frac (412364050081) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824728100162 : Int) * 549755813888 = (412364050081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK)) = q11EdgeS001G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F02LogUp_exact : rup (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK) = q11EdgeS001G037082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogArgument = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147540692784218600683695265013857286174521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (147540692784218600683695265013857286174521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK) = N3.frac (147540692784218600683695265013857286174521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196698411578696272282323218284416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824728100163 : Int)-1) * 196698411578696272282323218284416800000000 < (147540692784218600683695265013857286174521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193611369714839826801239484149923127095295 rfl
  have hInt18 : (147540692784218600683695265013857286174521 : Int) * 1099511627776 ≤ (824728100163 : Int) * 196698411578696272282323218284416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3087041863856445481083734134493672904704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK)) = N3.frac (824728100163) 1099511627776 := root129_rup_cert (824728100163 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F02LogUp = N3.frac (824728100163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824728100163 : Int) * 1099511627776 = (824728100163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082F02LogArgument / pow2z q11EdgeS001G037082F02LogK)) = q11EdgeS001G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F02LogY_exact : logCoordinate q11EdgeS001G037082F02LogDown = q11EdgeS001G037082F02LogY := by
  have hBridge1 : q11EdgeS001G037082F02LogDown = N3.frac (412364050081) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412364050081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137391763807 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082F02LogDown - (1 : Rat)) = N3.frac (-137391763807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412364050081 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962119863969 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082F02LogDown + (1 : Rat)) = N3.frac (962119863969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137391763807 : Int) * 549755813888 * (962119863969 : Int) = (-137391763807 : Int) * 549755813888 * (962119863969 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082F02LogDown - (1 : Rat)) / (q11EdgeS001G037082F02LogDown + (1 : Rat))) = N3.frac (-137391763807) (962119863969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082F02LogDown = ((q11EdgeS001G037082F02LogDown - (1 : Rat)) / (q11EdgeS001G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082F02LogDown = N3.frac (-137391763807) (962119863969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt23 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137391763807 : Int) * 962119863969 = (-137391763807 : Int) * 962119863969 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082F02LogDown = q11EdgeS001G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082F02LogH0 : Rat := ((87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484 : Rat) / 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795)
def q11EdgeS001G037082F02LogH1 : Rat := ((31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561 : Rat) / 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595)
def q11EdgeS001G037082F02LogH2 : Rat := ((20659762050937125463725538651099125302345344293756373786239920798250550304 : Rat) / 101792214364603965401318860417534094428294517853329879616905814433655692395)
def q11EdgeS001G037082F02LogH3 : Rat := ((3192532828686072320876085497095595490625481293885 : Rat) / 21993087155015875651810171426470659087778556173039)
def q11EdgeS001G037082F02LogH4 : Rat := ((383418867775517925368956 : Rat) / 3394140319693665902920857)
def q11EdgeS001G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F02LogP1 : Rat := ((18876496761998475133249 : Rat) / 925674632643727064432961)
def q11EdgeS001G037082F02LogP2 : Rat := ((356322130005738916359424536404694608305296001 : Rat) / 856873525520099051369227458174181522900463227521)
def q11EdgeS001G037082F02LogP3 : Rat := ((6726113533281730352307374838913825638832721162439535047670861837249 : Rat) / 793186085957952977153133977279486450090606632623349711300564787794719681)
def q11EdgeS001G037082F02LogP4 : Rat := ((126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001 : Rat) / 734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441)
def q11EdgeS001G037082F02LogP5 : Rat := ((2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249 : Rat) / 679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801)
def q11EdgeS001G037082F02LogP6 : Rat := ((45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001 : Rat) / 629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761)
theorem q11EdgeS001G037082F02LogH6_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 6 0 = q11EdgeS001G037082F02LogH6 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082F02LogH5_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 5 1 = q11EdgeS001G037082F02LogH5 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 925674632643727064432961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH6)) = q11EdgeS001G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 5 0 q11EdgeS001G037082F02LogH6 q11EdgeS001G037082F02LogH5 q11EdgeS001G037082F02LogH6_exact hBridge32
theorem q11EdgeS001G037082F02LogH4_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 4 2 = q11EdgeS001G037082F02LogH4 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH4 = N3.frac (383418867775517925368956) (3394140319693665902920857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10182420959080997708762571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (1 : Int) * (10182420959080997708762571 : Int) = (18876496761998475133249 : Int) * 925674632643727064432961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH5) = N3.frac (18876496761998475133249) (10182420959080997708762571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10182420959080997708762571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3394140319693665902920857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10182420959080997708762571 + (18876496761998475133249 : Int) * 9) * (3394140319693665902920857 : Int) = (383418867775517925368956 : Int) * 9 * 10182420959080997708762571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH5)) = N3.frac (383418867775517925368956) (3394140319693665902920857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3394140319693665902920857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3394140319693665902920857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383418867775517925368956 : Int) * 3394140319693665902920857 = (383418867775517925368956 : Int) * 3394140319693665902920857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH5)) = q11EdgeS001G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 4 1 q11EdgeS001G037082F02LogH5 q11EdgeS001G037082F02LogH4 q11EdgeS001G037082F02LogH5_exact hBridge32
theorem q11EdgeS001G037082F02LogH3_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 3 3 = q11EdgeS001G037082F02LogH3 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH3 = N3.frac (3192532828686072320876085497095595490625481293885) (21993087155015875651810171426470659087778556173039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH4 = N3.frac (383418867775517925368956) (3394140319693665902920857) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3394140319693665902920857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3141869593573696521687167346638665583968365167577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (383418867775517925368956 : Int) * (3141869593573696521687167346638665583968365167577 : Int) = (7237605016053685598416878636704272379588018044 : Int) * 925674632643727064432961 * 3394140319693665902920857 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH4) = N3.frac (7237605016053685598416878636704272379588018044) (3141869593573696521687167346638665583968365167577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3141869593573696521687167346638665583968365167577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21993087155015875651810171426470659087778556173039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3141869593573696521687167346638665583968365167577 + (7237605016053685598416878636704272379588018044 : Int) * 7) * (21993087155015875651810171426470659087778556173039 : Int) = (3192532828686072320876085497095595490625481293885 : Int) * 7 * 3141869593573696521687167346638665583968365167577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH4)) = N3.frac (3192532828686072320876085497095595490625481293885) (21993087155015875651810171426470659087778556173039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21993087155015875651810171426470659087778556173039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21993087155015875651810171426470659087778556173039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3192532828686072320876085497095595490625481293885 : Int) * 21993087155015875651810171426470659087778556173039 = (3192532828686072320876085497095595490625481293885 : Int) * 21993087155015875651810171426470659087778556173039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH4)) = q11EdgeS001G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 3 2 q11EdgeS001G037082F02LogH4 q11EdgeS001G037082F02LogH3 q11EdgeS001G037082F02LogH4_exact hBridge32
theorem q11EdgeS001G037082F02LogH2_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 2 4 = q11EdgeS001G037082F02LogH2 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH2 = N3.frac (20659762050937125463725538651099125302345344293756373786239920798250550304) (101792214364603965401318860417534094428294517853329879616905814433655692395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH3 = N3.frac (3192532828686072320876085497095595490625481293885) (21993087155015875651810171426470659087778556173039) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21993087155015875651810171426470659087778556173039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20358442872920793080263772083506818885658903570665975923381162886731138479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (3192532828686072320876085497095595490625481293885 : Int) * (20358442872920793080263772083506818885658903570665975923381162886731138479 : Int) = (60263835603266476692353313518461283337288144618079572571751582303882365 : Int) * 925674632643727064432961 * 21993087155015875651810171426470659087778556173039 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH3) = N3.frac (60263835603266476692353313518461283337288144618079572571751582303882365) (20358442872920793080263772083506818885658903570665975923381162886731138479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20358442872920793080263772083506818885658903570665975923381162886731138479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101792214364603965401318860417534094428294517853329879616905814433655692395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20358442872920793080263772083506818885658903570665975923381162886731138479 + (60263835603266476692353313518461283337288144618079572571751582303882365 : Int) * 5) * (101792214364603965401318860417534094428294517853329879616905814433655692395 : Int) = (20659762050937125463725538651099125302345344293756373786239920798250550304 : Int) * 5 * 20358442872920793080263772083506818885658903570665975923381162886731138479 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH3)) = N3.frac (20659762050937125463725538651099125302345344293756373786239920798250550304) (101792214364603965401318860417534094428294517853329879616905814433655692395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101792214364603965401318860417534094428294517853329879616905814433655692395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101792214364603965401318860417534094428294517853329879616905814433655692395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20659762050937125463725538651099125302345344293756373786239920798250550304 : Int) * 101792214364603965401318860417534094428294517853329879616905814433655692395 = (20659762050937125463725538651099125302345344293756373786239920798250550304 : Int) * 101792214364603965401318860417534094428294517853329879616905814433655692395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH3)) = q11EdgeS001G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 2 3 q11EdgeS001G037082F02LogH3 q11EdgeS001G037082F02LogH2 q11EdgeS001G037082F02LogH3_exact hBridge32
theorem q11EdgeS001G037082F02LogH1_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 1 5 = q11EdgeS001G037082F02LogH1 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH1 = N3.frac (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561) (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH2 = N3.frac (20659762050937125463725538651099125302345344293756373786239920798250550304) (101792214364603965401318860417534094428294517853329879616905814433655692395) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101792214364603965401318860417534094428294517853329879616905814433655692395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (20659762050937125463725538651099125302345344293756373786239920798250550304 : Int) * (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) = (389983931458173624497367833213167335980275536121088637354986348432032002841639990004873977457696 : Int) * 925674632643727064432961 * 101792214364603965401318860417534094428294517853329879616905814433655692395 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH2) = N3.frac (389983931458173624497367833213167335980275536121088637354986348432032002841639990004873977457696) (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 + (389983931458173624497367833213167335980275536121088637354986348432032002841639990004873977457696 : Int) * 3) * (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) = (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561 : Int) * 3 * 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH2)) = N3.frac (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561) (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561 : Int) * 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 = (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561 : Int) * 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH2)) = q11EdgeS001G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 1 4 q11EdgeS001G037082F02LogH2 q11EdgeS001G037082F02LogH1 q11EdgeS001G037082F02LogH2_exact hBridge32
theorem q11EdgeS001G037082F02LogH0_exact : hsum (q11EdgeS001G037082F02LogY ^ 2) 0 6 = q11EdgeS001G037082F02LogH0 := by
  have hBridge1 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt2 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge6 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge8 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F02LogH0 = N3.frac (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484) (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F02LogH1 = N3.frac (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561) (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595) := rfl
  have hInt19 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18876496761998475133249 : Int) * (31798807477440271235718622341787203474610352220440866587945666191130133393230967861781700815801561 : Int) * (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) = (600250086383314179085200514525651234670716945836335823361049006788779250954183038409522806288974944171851236624217201689 : Int) * 925674632643727064432961 * 94226470637946292833663763525722108415890230052959333851772039528094304171167983615330480515031595 := rfl
  have hBridge23 : ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH1) = N3.frac (600250086383314179085200514525651234670716945836335823361049006788779250954183038409522806288974944171851236624217201689) (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 + (600250086383314179085200514525651234670716945836335823361049006788779250954183038409522806288974944171851236624217201689 : Int) * 1) * (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) = (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484 : Int) * 1 * 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH1)) = N3.frac (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484) (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484 : Int) * 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 = (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484 : Int) * 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F02LogY ^ 2) * q11EdgeS001G037082F02LogH1)) = q11EdgeS001G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 0 5 q11EdgeS001G037082F02LogH1 q11EdgeS001G037082F02LogH0 q11EdgeS001G037082F02LogH1_exact hBridge32
theorem q11EdgeS001G037082F02LogP0_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F02LogP0 := by
  have hBridge1 : q11EdgeS001G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082F02LogP1_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F02LogP1 := by
  have hBridge1 : q11EdgeS001G037082F02LogP1 = N3.frac (18876496761998475133249) (925674632643727064432961) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18876496761998475133249 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 1 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP0 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18876496761998475133249 : Int) * 925674632643727064432961 = (18876496761998475133249 : Int) * 925674632643727064432961 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP0 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 0 q11EdgeS001G037082F02LogP0 q11EdgeS001G037082F02LogP1 q11EdgeS001G037082F02LogP0_exact hBridge19
theorem q11EdgeS001G037082F02LogP2_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F02LogP2 := by
  have hBridge1 : q11EdgeS001G037082F02LogP2 = N3.frac (356322130005738916359424536404694608305296001) (856873525520099051369227458174181522900463227521) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP1 = N3.frac (18876496761998475133249) (925674632643727064432961) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856873525520099051369227458174181522900463227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18876496761998475133249 : Int) * (18876496761998475133249 : Int) * (856873525520099051369227458174181522900463227521 : Int) = (356322130005738916359424536404694608305296001 : Int) * 925674632643727064432961 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP1 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (356322130005738916359424536404694608305296001) (856873525520099051369227458174181522900463227521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856873525520099051369227458174181522900463227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856873525520099051369227458174181522900463227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356322130005738916359424536404694608305296001 : Int) * 856873525520099051369227458174181522900463227521 = (356322130005738916359424536404694608305296001 : Int) * 856873525520099051369227458174181522900463227521 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP1 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 1 q11EdgeS001G037082F02LogP1 q11EdgeS001G037082F02LogP2 q11EdgeS001G037082F02LogP1_exact hBridge19
theorem q11EdgeS001G037082F02LogP3_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F02LogP3 := by
  have hBridge1 : q11EdgeS001G037082F02LogP3 = N3.frac (6726113533281730352307374838913825638832721162439535047670861837249) (793186085957952977153133977279486450090606632623349711300564787794719681) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP2 = N3.frac (356322130005738916359424536404694608305296001) (856873525520099051369227458174181522900463227521) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (856873525520099051369227458174181522900463227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793186085957952977153133977279486450090606632623349711300564787794719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356322130005738916359424536404694608305296001 : Int) * (18876496761998475133249 : Int) * (793186085957952977153133977279486450090606632623349711300564787794719681 : Int) = (6726113533281730352307374838913825638832721162439535047670861837249 : Int) * 856873525520099051369227458174181522900463227521 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP2 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (6726113533281730352307374838913825638832721162439535047670861837249) (793186085957952977153133977279486450090606632623349711300564787794719681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793186085957952977153133977279486450090606632623349711300564787794719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793186085957952977153133977279486450090606632623349711300564787794719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6726113533281730352307374838913825638832721162439535047670861837249 : Int) * 793186085957952977153133977279486450090606632623349711300564787794719681 = (6726113533281730352307374838913825638832721162439535047670861837249 : Int) * 793186085957952977153133977279486450090606632623349711300564787794719681 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP2 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 2 q11EdgeS001G037082F02LogP2 q11EdgeS001G037082F02LogP3 q11EdgeS001G037082F02LogP2_exact hBridge19
theorem q11EdgeS001G037082F02LogP4_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F02LogP4 := by
  have hBridge1 : q11EdgeS001G037082F02LogP4 = N3.frac (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001) (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP3 = N3.frac (6726113533281730352307374838913825638832721162439535047670861837249) (793186085957952977153133977279486450090606632623349711300564787794719681) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (793186085957952977153133977279486450090606632623349711300564787794719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6726113533281730352307374838913825638832721162439535047670861837249 : Int) * (18876496761998475133249 : Int) * (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 : Int) = (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001 : Int) * 793186085957952977153133977279486450090606632623349711300564787794719681 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP3 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001) (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001 : Int) * 734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 = (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001 : Int) * 734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP3 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 3 q11EdgeS001G037082F02LogP3 q11EdgeS001G037082F02LogP4 q11EdgeS001G037082F02LogP3_exact hBridge19
theorem q11EdgeS001G037082F02LogP5_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F02LogP5 := by
  have hBridge1 : q11EdgeS001G037082F02LogP5 = N3.frac (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249) (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP4 = N3.frac (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001) (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126965460331826705802196927932947120236434488808767891997193080995538026990530864226592001 : Int) * (18876496761998475133249 : Int) * (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 : Int) = (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249 : Int) * 734232238737243840262315040460172273370573221191890913130691217102033538996114158041536211805441 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP4 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249) (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249 : Int) * 679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 = (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249 : Int) * 679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP4 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 4 q11EdgeS001G037082F02LogP4 q11EdgeS001G037082F02LogP5 q11EdgeS001G037082F02LogP4_exact hBridge19
theorem q11EdgeS001G037082F02LogP6_exact : (q11EdgeS001G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F02LogP6 := by
  have hBridge1 : q11EdgeS001G037082F02LogP6 = N3.frac (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001) (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761) := rfl
  have hBridge2 : q11EdgeS001G037082F02LogP5 = N3.frac (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249) (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801) := rfl
  have hBridge3 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hInt4 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge8 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge10 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge9.trans hBridge8
  have hInt11 : (679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2396663100839372652211311510641852039382121008202742612283806734745294424220087117317611540064902336527632541249 : Int) * (18876496761998475133249 : Int) * (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 : Int) = (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001 : Int) * 679660157868279500183452227606095960971188854859579353722071830834918189777541461210300491019882330927732233954719540801 * 925674632643727064432961 := rfl
  have hBridge15 : (q11EdgeS001G037082F02LogP5 * (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001) (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001 : Int) * 629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 = (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001 : Int) * 629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 := rfl
  have hBridge19 : (q11EdgeS001G037082F02LogP5 * (q11EdgeS001G037082F02LogY ^ 2)) = q11EdgeS001G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02LogY ^ 2) 5 q11EdgeS001G037082F02LogP5 q11EdgeS001G037082F02LogP6 q11EdgeS001G037082F02LogP5_exact hBridge19
def q11EdgeS001G037082F02LogPositive : QI := ⟨((1747216486025 : Rat) / 549755813888), ((1747216486049 : Rat) / 549755813888)⟩
theorem q11EdgeS001G037082F02LogPositive_exact : logPos q11EdgeS001G037082F02LogArgument q11EdgeS001G037082F02LogK = q11EdgeS001G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082F02LogArgument q11EdgeS001G037082F02LogK q11EdgeS001G037082F02LogDown q11EdgeS001G037082F02LogUp q11EdgeS001G037082F02LogY q11EdgeS001G037082F02LogH0 q11EdgeS001G037082F02LogP6 q11EdgeS001G037082F02LogPositive
    q11EdgeS001G037082F02LogDown_exact q11EdgeS001G037082F02LogUp_exact q11EdgeS001G037082F02LogY_exact q11EdgeS001G037082F02LogH0_exact q11EdgeS001G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02LogDown = N3.frac (412364050081) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082F02LogUp = N3.frac (824728100163) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082F02LogY = N3.frac (-137391763807) (962119863969) := rfl
  have hBridge7 : q11EdgeS001G037082F02LogH0 = N3.frac (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484) (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795) := rfl
  have hBridge8 : q11EdgeS001G037082F02LogP6 = N3.frac (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001) (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412364050081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412364050080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962119863969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962119863968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137391763807 : Int) * 1 < (0 : Int) * 962119863969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137391763806 rfl
  have hBridge16 : q11EdgeS001G037082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082F02LogY) = N3.frac (137391763807) (962119863969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137391763807) (962119863969))
  have hInt18 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137391763807 : Int) * (87823303679479183369294903057307966225973286652815686217693600630603280272405337227064752487173874079897487927479891604484 : Int) * (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) = (-12066198595881437994247407776978618280978454988495158372325984362135232139105736712067064801612708704526435108104951212065227990110588 : Int) * 962119863969 * 87223053593095869190209702542782314991302569706979350394332551623814501021451154188655229680884899135725636690855674402795 := rfl
  have hBridge22 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0) = N3.frac (-12066198595881437994247407776978618280978454988495158372325984362135232139105736712067064801612708704526435108104951212065227990110588) (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12066198595881437994247407776978618280978454988495158372325984362135232139105736712067064801612708704526435108104951212065227990110588 : Int) * (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) = (-24132397191762875988494815553957236561956909976990316744651968724270464278211473424134129603225417409052870216209902424130455980221176 : Int) * 1 * 83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) = N3.frac (-24132397191762875988494815553957236561956909976990316744651968724270464278211473424134129603225417409052870216209902424130455980221176) (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (605312100329844576910647364393573559335768050266542339331902537440908575895033580101361207896106921765151711644755383730498073102956012222601449718009509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137391763807 : Int) * (45240603262595642759702355350855192847531022349187331021385432292976860632461605869482609461657441163165911114457546736083103763888001 : Int) * (605312100329844576910647364393573559335768050266542339331902537440908575895033580101361207896106921765151711644755383730498073102956012222601449718009509409 : Int) = (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 962119863969 * 629144166957297169042051476274142444168751167199447433417802719721064256299760350906395773961699631593890883666617656616809254920525265368741761 := rfl
  have hBridge32 : ((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) = N3.frac (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807) (605312100329844576910647364393573559335768050266542339331902537440908575895033580101361207896106921765151711644755383730498073102956012222601449718009509409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962119863969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137391763807 : Int) * (-137391763807 : Int) * (925674632643727064432961 : Int) = (18876496761998475133249 : Int) * 962119863969 * 962119863969 := rfl
  have hBridge37 : (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) = N3.frac (18876496761998475133249) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082F02LogY ^ 2) = (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogY) := pow_two q11EdgeS001G037082F02LogY
  have hBridge39 : (q11EdgeS001G037082F02LogY ^ 2) = N3.frac (18876496761998475133249) (925674632643727064432961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 925674632643727064432961 - (18876496761998475133249 : Int) * 1) * (925674632643727064432961 : Int) = (906798135881728589299712 : Int) * 1 * 925674632643727064432961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2)) = N3.frac (906798135881728589299712) (925674632643727064432961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (605312100329844576910647364393573559335768050266542339331902537440908575895033580101361207896106921765151711644755383730498073102956012222601449718009509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (925674632643727064432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (592968484658707887721079285874707347199287258450897169543684435526501544129473647407658757263682480186659501295659193642796085449404682106053935603885539328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (906798135881728589299712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 925674632643727064432961 * (592968484658707887721079285874707347199287258450897169543684435526501544129473647407658757263682480186659501295659193642796085449404682106053935603885539328 : Int) = (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 605312100329844576910647364393573559335768050266542339331902537440908575895033580101361207896106921765151711644755383730498073102956012222601449718009509409 * (906798135881728589299712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))) = N3.frac (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807) (592968484658707887721079285874707347199287258450897169543684435526501544129473647407658757263682480186659501295659193642796085449404682106053935603885539328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (592968484658707887721079285874707347199287258450897169543684435526501544129473647407658757263682480186659501295659193642796085449404682106053935603885539328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * (296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 : Int) = (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 1 * 592968484658707887721079285874707347199287258450897169543684435526501544129473647407658757263682480186659501295659193642796085449404682106053935603885539328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2)))) = N3.frac (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807) (296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G037082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G037082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824728100163 : Int) * 549755813888 - (412364050081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824728100162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412364050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (824728100162 : Int) = (1 : Int) * 1099511627776 * (412364050081 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) / q11EdgeS001G037082F02LogDown) = N3.frac (1) (824728100162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24132397191762875988494815553957236561956909976990316744651968724270464278211473424134129603225417409052870216209902424130455980221176 : Int) * 296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 - (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355) * (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) = (-32824819184165095978382371091727369167543812974777687026064242338196803482954111809405257826902914009875534424605429237215349115667280613833020545533520877663 : Int) * 83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 * 296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) = N3.frac (-32824819184165095978382371091727369167543812974777687026064242338196803482954111809405257826902914009875534424605429237215349115667280613833020545533520877663) (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32824819184165095978382371091727369167543812974777687026064242338196803482954111809405257826902914009875534424605429237215349115667280613833020545533520877663 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) * (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Int) = (6919414002782692233842872582909930087809974743723078838147888641756242039686714976425793549575855086920978198715946304232855380146754333491422438022080730449780073213125213 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogK : Rat) * L2.lo)) = N3.frac (6919414002782692233842872582909930087809974743723078838147888641756242039686714976425793549575855086920978198715946304232855380146754333491422438022080730449780073213125213) (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24132397191762875988494815553957236561956909976990316744651968724270464278211473424134129603225417409052870216209902424130455980221176 : Int) * 296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 + (6215686277940734147788375663986279271167417985704784062086911379507267260931521590615879548450062579033690208191507404092593556651572929393379807 : Int) * 83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355) * (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) = (-32824819179379017544368005797930319906274377935978775177071558610389881720733516018487986202128686757568986238749487776907888414515983575211309389900618426273 : Int) * 83919032457950194342860377197045674302210937784599112791287221076853077783648196018967014143613430436010635241111976762628880713393355 * 296484242329353943860539642937353673599643629225448584771842217763250772064736823703829378631841240093329750647829596821398042724702341053026967801942769664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) = N3.frac (-32824819179379017544368005797930319906274377935978775177071558610389881720733516018487986202128686757568986238749487776907888414515983575211309389900618426273) (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824728100162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32824819179379017544368005797930319906274377935978775177071558610389881720733516018487986202128686757568986238749487776907888414515983575211309389900618426273 : Int) * 824728100162 + (1 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) * (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) = (-32824819179240612616399164103248938966310652373503409955332674559736751267638678563763744346587876240532344012449697684465484184806132824114051300079670683553 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 * 824728100162 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) / q11EdgeS001G037082F02LogDown)) = N3.frac (-32824819179240612616399164103248938966310652373503409955332674559736751267638678563763744346587876240532344012449697684465484184806132824114051300079670683553) (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32824819179240612616399164103248938966310652373503409955332674559736751267638678563763744346587876240532344012449697684465484184806132824114051300079670683553 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640) * (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Int) = (6919414002876619299931624168964969236963964524414772771490076175415586536242066796700828858729214617464745402352535849290715272054603068606476768422526710533952835378552227 : Int) * 114146433296801268386307762530881164335862797251797705137159253838851547244923677125974310773258877435931953999414394776238246449010401305415382603747966320640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) / q11EdgeS001G037082F02LogDown)) + ((q11EdgeS001G037082F02LogK : Rat) * L2.hi)) = N3.frac (6919414002876619299931624168964969236963964524414772771490076175415586536242066796700828858729214617464745402352535849290715272054603068606476768422526710533952835378552227) (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494432972050 : Int) * 2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 ≤ (6919414002782692233842872582909930087809974743723078838147888641756242039686714976425793549575855086920978198715946304232855380146754333491422438022080730449780073213125213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896890434717066077861251405962488042453489395620761768909222471013301518864777985964258203116442310583021891059955254990125535887840272781239540366536919771757513736716288 rfl
  have hInt115 : (6919414002782692233842872582909930087809974743723078838147888641756242039686714976425793549575855086920978198715946304232855380146754333491422438022080730449780073213125213 : Int) * 1099511627776 < ((3494432972050 : Int)+1) * 2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280280000173705185000148483618832993615671013387220583102634634982859889462776280507114606737280785042511289165691618030776076375083946453520412250115880228242486263283711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogK : Rat) * L2.lo))) = N3.frac (3494432972050) 1099511627776 := root129_rdn_cert (3494432972050 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494432972098 : Int)-1) * 2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 < (6919414002876619299931624168964969236963964524414772771490076175415586536242066796700828858729214617464745402352535849290715272054603068606476768422526710533952835378552227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1843781322318002790453293809349756400396602024098246370792595769915820122438400244895465987132125297853199860205378077549922696266439430019603246088326542682520266999857151 rfl
  have hInt119 : (6919414002876619299931624168964969236963964524414772771490076175415586536242066796700828858729214617464745402352535849290715272054603068606476768422526710533952835378552227 : Int) * 1099511627776 ≤ (3494432972098 : Int) * 2177170434890771262861399889581321036069160409007982352011857105996161408327554266471372809853723095625533180225646873020901612262924219234759952616652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333389112572768472408106080231564635672558384909735981219261336080341285889154021575906822721597797772333320020268795470978915996484789215156706528326257317479733000142848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) / q11EdgeS001G037082F02LogDown)) + ((q11EdgeS001G037082F02LogK : Rat) * L2.hi))) = N3.frac (3494432972098) 1099511627776 := root129_rup_cert (3494432972098 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082F02LogPositive.lo = N3.frac (1747216486025) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G037082F02LogPositive.hi = N3.frac (1747216486049) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494432972050 : Int) * 549755813888 = (1747216486025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogK : Rat) * L2.lo))) = q11EdgeS001G037082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494432972098 : Int) * 549755813888 = (1747216486049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082F02LogY * q11EdgeS001G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F02LogY) * q11EdgeS001G037082F02LogP6) / ((1 : Rat) - (q11EdgeS001G037082F02LogY ^ 2))))) + ((q11EdgeS001G037082F02LogUp - q11EdgeS001G037082F02LogDown) / q11EdgeS001G037082F02LogDown)) + ((q11EdgeS001G037082F02LogK : Rat) * L2.hi))) = q11EdgeS001G037082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082F02LogValue : QI := ⟨((1747216486025 : Rat) / 549755813888), ((1747216486049 : Rat) / 549755813888)⟩
theorem q11EdgeS001G037082F02LogValue_exact : logI q11EdgeS001G037082F02LogArgument = q11EdgeS001G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082F02LogArgument q11EdgeS001G037082F02LogK q11EdgeS001G037082F02LogPositive q11EdgeS001G037082F02LogValue q11EdgeS001G037082F02LogK_exact q11EdgeS001G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02LogArgument = N3.frac (147540692784218600683695265013857286174521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (147540692784218600683695265013857286174521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147540692784218600683695265013857286174520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F02LogPositive.lo = N3.frac (1747216486025) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082F02LogPositive.hi = N3.frac (1747216486049) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G037082F02LogValue.lo = N3.frac (1747216486025) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082F02LogValue.hi = N3.frac (1747216486049) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747216486025 : Int) * 549755813888 = (1747216486025 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082F02LogPositive.lo = q11EdgeS001G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747216486049 : Int) * 549755813888 = (1747216486049 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G037082F02LogPositive.hi = q11EdgeS001G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082F02AtanMagnitude : Rat := ((383962671661404821461 : Rat) / 10647044418750000000)
def q11EdgeS001G037082F02AtanReduced : Rat := ((10647044418750000000 : Rat) / 383962671661404821461)
def q11EdgeS001G037082F02AtanRatio : Rat := ((10647044418750000000 : Rat) / 383962671661404821461)
def q11EdgeS001G037082F02AtanDown : Rat := ((30488768841 : Rat) / 1099511627776)
def q11EdgeS001G037082F02AtanUp : Rat := ((15244384421 : Rat) / 549755813888)
def q11EdgeS001G037082F02AtanIndex : Nat := 0
theorem q11EdgeS001G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082F02AtanArgument = q11EdgeS001G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082F02AtanArgument = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (383962671661404821461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383962671661404821461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082F02AtanMagnitude = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383962671661404821461 : Int) * 10647044418750000000 = (383962671661404821461 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082F02AtanArgument = q11EdgeS001G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082F02AtanMagnitude = q11EdgeS001G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G037082F02AtanMagnitude = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (383962671661404821461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373315627242654821460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (383962671661404821461 : Int) = (10647044418750000000 : Int) * 1 * (383962671661404821461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082F02AtanMagnitude) = N3.frac (10647044418750000000) (383962671661404821461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082F02AtanReduced = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hInt14 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 383962671661404821461 = (10647044418750000000 : Int) * 383962671661404821461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082F02AtanMagnitude) = q11EdgeS001G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082F02AtanIndex_exact : atIdx q11EdgeS001G037082F02AtanReduced = q11EdgeS001G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G037082F02AtanReduced = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (383962671661404821461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383962671661404821460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 383962671661404821461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298786316311404821460 rfl
  have hBridge13 : q11EdgeS001G037082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082F02AtanIndex]
theorem q11EdgeS001G037082F02AtanRatio_exact : (q11EdgeS001G037082F02AtanReduced - (q11EdgeS001G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082F02AtanReduced * ((q11EdgeS001G037082F02AtanIndex : Rat) / 4)) = q11EdgeS001G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G037082F02AtanReduced = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 383962671661404821461) * (383962671661404821461 : Int) = (10647044418750000000 : Int) * 383962671661404821461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082F02AtanReduced - ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (383962671661404821461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 383962671661404821461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082F02AtanReduced * ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082F02AtanReduced * ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (383962671661404821461 : Int) = (10647044418750000000 : Int) * 383962671661404821461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F02AtanReduced - ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F02AtanReduced * ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (383962671661404821461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082F02AtanRatio = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hInt35 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (383962671661404821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 383962671661404821461 = (10647044418750000000 : Int) * 383962671661404821461 := rfl
  have hBridge38 : ((q11EdgeS001G037082F02AtanReduced - ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F02AtanReduced * ((q11EdgeS001G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082F02AtanDown_exact : rdn q11EdgeS001G037082F02AtanRatio = q11EdgeS001G037082F02AtanDown := by
  have hBridge1 : q11EdgeS001G037082F02AtanRatio = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hInt2 : 0 < (383962671661404821461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30488768841 : Int) * 383962671661404821461 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5835252352695103299 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((30488768841 : Int)+1) * 383962671661404821461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378127419308709718161 rfl
  have hBridge5 : (rdn q11EdgeS001G037082F02AtanRatio) = N3.frac (30488768841) 1099511627776 := root129_rdn_cert (30488768841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30488768841 : Int) * 1099511627776 = (30488768841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082F02AtanRatio) = q11EdgeS001G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082F02AtanUp_exact : rup q11EdgeS001G037082F02AtanRatio = q11EdgeS001G037082F02AtanUp := by
  have hBridge1 : q11EdgeS001G037082F02AtanRatio = N3.frac (10647044418750000000) (383962671661404821461) := rfl
  have hInt2 : 0 < (383962671661404821461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30488768842 : Int)-1) * 383962671661404821461 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5835252352695103298 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (30488768842 : Int) * 383962671661404821461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378127419308709718162 rfl
  have hBridge5 : (rup q11EdgeS001G037082F02AtanRatio) = N3.frac (30488768842) 1099511627776 := root129_rup_cert (30488768842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F02AtanUp = N3.frac (15244384421) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30488768842 : Int) * 549755813888 = (15244384421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082F02AtanRatio) = q11EdgeS001G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082F02AtanH0 : Rat := ((993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G037082F02AtanH1 : Rat := ((821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G037082F02AtanH2 : Rat := ((135972547802066284431120089662411648128651724725039792892568012922701755277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G037082F02AtanH3 : Rat := ((16066909538462286645150703268605363747916339297895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G037082F02AtanH4 : Rat := ((13289817930531961529418407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F02AtanP1 : Rat := ((929565025439932483281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082F02AtanP2 : Rat := ((864091136521142324832370283895787344524961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082F02AtanP3 : Rat := ((803228899302695837682208138081182871355613674580583792019677041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082F02AtanP4 : Rat := ((746653492214399423235757019099994529338814932275199323841283542879007176062752051521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082F02AtanP5 : Rat := ((694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082F02AtanP6 : Rat := ((645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082F02AtanH6_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 6 0 = q11EdgeS001G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082F02AtanH5_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 5 1 = q11EdgeS001G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-929565025439932483281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH6)) = q11EdgeS001G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 5 0 q11EdgeS001G037082F02AtanH6 q11EdgeS001G037082F02AtanH5 q11EdgeS001G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_498986ebbed31daf : q11EdgeS001G037082F02AtanH4 = N3.frac (13289817930531961529418407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanH4_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 4 2 = q11EdgeS001G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH4 = N3.frac (13289817930531961529418407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_498986ebbed31daf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-929565025439932483281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-929565025439932483281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH5) = N3.frac (-929565025439932483281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-929565025439932483281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289817930531961529418407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH5)) = N3.frac (13289817930531961529418407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289817930531961529418407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289817930531961529418407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH5)) = q11EdgeS001G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 4 1 q11EdgeS001G037082F02AtanH5 q11EdgeS001G037082F02AtanH4 q11EdgeS001G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96b7304edae6b645 : q11EdgeS001G037082F02AtanH3 = N3.frac (16066909538462286645150703268605363747916339297895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanH3_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 3 3 = q11EdgeS001G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH3 = N3.frac (16066909538462286645150703268605363747916339297895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96b7304edae6b645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH4 = N3.frac (13289817930531961529418407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_498986ebbed31daf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-929565025439932483281 : Int) * (13289817930531961529418407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1372638882520779298547127324821352614131239263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH4) = N3.frac (-1372638882520779298547127324821352614131239263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1372638882520779298547127324821352614131239263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066909538462286645150703268605363747916339297895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH4)) = N3.frac (16066909538462286645150703268605363747916339297895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066909538462286645150703268605363747916339297895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066909538462286645150703268605363747916339297895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH4)) = q11EdgeS001G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 3 2 q11EdgeS001G037082F02AtanH4 q11EdgeS001G037082F02AtanH3 q11EdgeS001G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_feb69d4c63d0e73d : q11EdgeS001G037082F02AtanH2 = N3.frac (135972547802066284431120089662411648128651724725039792892568012922701755277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanH2_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 2 4 = q11EdgeS001G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH2 = N3.frac (135972547802066284431120089662411648128651724725039792892568012922701755277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feb69d4c63d0e73d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH3 = N3.frac (16066909538462286645150703268605363747916339297895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96b7304edae6b645
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-929565025439932483281 : Int) * (16066909538462286645150703268605363747916339297895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-14935237173861789358763578958615518012907066876573376559132915365993495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH3) = N3.frac (-14935237173861789358763578958615518012907066876573376559132915365993495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-14935237173861789358763578958615518012907066876573376559132915365993495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135972547802066284431120089662411648128651724725039792892568012922701755277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH3)) = N3.frac (135972547802066284431120089662411648128651724725039792892568012922701755277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135972547802066284431120089662411648128651724725039792892568012922701755277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135972547802066284431120089662411648128651724725039792892568012922701755277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH3)) = q11EdgeS001G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 2 3 q11EdgeS001G037082F02AtanH3 q11EdgeS001G037082F02AtanH2 q11EdgeS001G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f268d2903a603d56 : q11EdgeS001G037082F02AtanH1 = N3.frac (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanH1_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 1 5 = q11EdgeS001G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH1 = N3.frac (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f268d2903a603d56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH2 = N3.frac (135972547802066284431120089662411648128651724725039792892568012922701755277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feb69d4c63d0e73d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-929565025439932483281 : Int) * (135972547802066284431120089662411648128651724725039792892568012922701755277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-126395324856760181351478755897789454694513477034822463030845190255460960185880268823748156023837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH2) = N3.frac (-126395324856760181351478755897789454694513477034822463030845190255460960185880268823748156023837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-126395324856760181351478755897789454694513477034822463030845190255460960185880268823748156023837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH2)) = N3.frac (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH2)) = q11EdgeS001G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 1 4 q11EdgeS001G037082F02AtanH2 q11EdgeS001G037082F02AtanH1 q11EdgeS001G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b61aa6afa5b019eb : q11EdgeS001G037082F02AtanH0 = N3.frac (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanH0_exact : hsum (-q11EdgeS001G037082F02AtanDown ^ 2) 0 6 = q11EdgeS001G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge8 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (-929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F02AtanH0 = N3.frac (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b61aa6afa5b019eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F02AtanH1 = N3.frac (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f268d2903a603d56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-929565025439932483281 : Int) * (821975822854980101178028920607584195757957700676206849040518483440788211544988970952369159002510249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-254693325561066338023863911361467638213027118180036097936320454027537989497469665545680354246743318121551031918407882323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH1) = N3.frac (-254693325561066338023863911361467638213027118180036097936320454027537989497469665545680354246743318121551031918407882323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-254693325561066338023863911361467638213027118180036097936320454027537989497469665545680354246743318121551031918407882323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH1)) = N3.frac (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F02AtanDown ^ 2)) * q11EdgeS001G037082F02AtanH1)) = q11EdgeS001G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F02AtanDown ^ 2) 0 5 q11EdgeS001G037082F02AtanH1 q11EdgeS001G037082F02AtanH0 q11EdgeS001G037082F02AtanH1_exact hBridge33
theorem q11EdgeS001G037082F02AtanP0_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68aacf19315d6314 : q11EdgeS001G037082F02AtanP1 = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP1_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP1 = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68aacf19315d6314
  have hBridge2 : q11EdgeS001G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP0 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (929565025439932483281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (929565025439932483281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP0 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 0 q11EdgeS001G037082F02AtanP0 q11EdgeS001G037082F02AtanP1 q11EdgeS001G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afb24653354e54c3 : q11EdgeS001G037082F02AtanP2 = N3.frac (864091136521142324832370283895787344524961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP2_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP2 = N3.frac (864091136521142324832370283895787344524961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afb24653354e54c3
  have hBridge2 : q11EdgeS001G037082F02AtanP1 = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68aacf19315d6314
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (929565025439932483281 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (864091136521142324832370283895787344524961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP1 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (864091136521142324832370283895787344524961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (864091136521142324832370283895787344524961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (864091136521142324832370283895787344524961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP1 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 1 q11EdgeS001G037082F02AtanP1 q11EdgeS001G037082F02AtanP2 q11EdgeS001G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60e98690c34c4229 : q11EdgeS001G037082F02AtanP3 = N3.frac (803228899302695837682208138081182871355613674580583792019677041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP3_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP3 = N3.frac (803228899302695837682208138081182871355613674580583792019677041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60e98690c34c4229
  have hBridge2 : q11EdgeS001G037082F02AtanP2 = N3.frac (864091136521142324832370283895787344524961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afb24653354e54c3
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (864091136521142324832370283895787344524961 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (803228899302695837682208138081182871355613674580583792019677041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP2 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (803228899302695837682208138081182871355613674580583792019677041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (803228899302695837682208138081182871355613674580583792019677041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (803228899302695837682208138081182871355613674580583792019677041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP2 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 2 q11EdgeS001G037082F02AtanP2 q11EdgeS001G037082F02AtanP3 q11EdgeS001G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f15eecfbbb8cd7de : q11EdgeS001G037082F02AtanP4 = N3.frac (746653492214399423235757019099994529338814932275199323841283542879007176062752051521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP4_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP4 = N3.frac (746653492214399423235757019099994529338814932275199323841283542879007176062752051521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15eecfbbb8cd7de
  have hBridge2 : q11EdgeS001G037082F02AtanP3 = N3.frac (803228899302695837682208138081182871355613674580583792019677041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60e98690c34c4229
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (803228899302695837682208138081182871355613674580583792019677041 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (746653492214399423235757019099994529338814932275199323841283542879007176062752051521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP3 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (746653492214399423235757019099994529338814932275199323841283542879007176062752051521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746653492214399423235757019099994529338814932275199323841283542879007176062752051521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (746653492214399423235757019099994529338814932275199323841283542879007176062752051521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP3 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 3 q11EdgeS001G037082F02AtanP3 q11EdgeS001G037082F02AtanP4 q11EdgeS001G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd97136dff91e0cc : q11EdgeS001G037082F02AtanP5 = N3.frac (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP5_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP5 = N3.frac (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd97136dff91e0cc
  have hBridge2 : q11EdgeS001G037082F02AtanP4 = N3.frac (746653492214399423235757019099994529338814932275199323841283542879007176062752051521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15eecfbbb8cd7de
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (746653492214399423235757019099994529338814932275199323841283542879007176062752051521 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP4 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP4 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 4 q11EdgeS001G037082F02AtanP4 q11EdgeS001G037082F02AtanP5 q11EdgeS001G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0efcb3827c3308c1 : q11EdgeS001G037082F02AtanP6 = N3.frac (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanP6_exact : (q11EdgeS001G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G037082F02AtanP6 = N3.frac (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0efcb3827c3308c1
  have hBridge2 : q11EdgeS001G037082F02AtanP5 = N3.frac (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd97136dff91e0cc
  have hBridge3 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30488768841 : Int) * (30488768841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (929565025439932483281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F02AtanDown ^ 2) = (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanDown) := pow_two q11EdgeS001G037082F02AtanDown
  have hBridge10 : (q11EdgeS001G037082F02AtanDown ^ 2) = N3.frac (929565025439932483281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (694062972485092630200443592283732609891285476936308630524018106395160854517150783430025343337610783120401 : Int) * (929565025439932483281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F02AtanP5 * (q11EdgeS001G037082F02AtanDown ^ 2)) = N3.frac (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F02AtanP5 * (q11EdgeS001G037082F02AtanDown ^ 2)) = q11EdgeS001G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F02AtanDown ^ 2) 5 q11EdgeS001G037082F02AtanP5 q11EdgeS001G037082F02AtanP6 q11EdgeS001G037082F02AtanP5_exact hBridge19
def q11EdgeS001G037082F02AtanSeries : QI := ⟨((476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Rat) / (5005 * 2 ^ 520)), ((476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082F02AtanShifted : QI := ⟨((476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Rat) / (5005 * 2 ^ 520)), ((476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082F02AtanPositive : QI := ⟨((505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G037082F02AtanValue : QI := ⟨((1696627868189 : Rat) / 1099511627776), ((1696627868191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a407777eef5d0307 : q11EdgeS001G037082F02AtanSeries.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa577f5903c40071 : q11EdgeS001G037082F02AtanSeries.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanSeries_exact : atser q11EdgeS001G037082F02AtanRatio = q11EdgeS001G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082F02AtanRatio q11EdgeS001G037082F02AtanDown q11EdgeS001G037082F02AtanUp q11EdgeS001G037082F02AtanH0 q11EdgeS001G037082F02AtanP6 q11EdgeS001G037082F02AtanSeries
    q11EdgeS001G037082F02AtanDown_exact q11EdgeS001G037082F02AtanUp_exact q11EdgeS001G037082F02AtanH0_exact q11EdgeS001G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02AtanDown = N3.frac (30488768841) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082F02AtanUp = N3.frac (15244384421) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082F02AtanH0 = N3.frac (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b61aa6afa5b019eb
  have hBridge7 : q11EdgeS001G037082F02AtanP6 = N3.frac (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0efcb3827c3308c1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30488768841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30488768841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30488768841 : Int) * (993911509737898740679505017309798103978723703121071016341867531814121796486986390266867780658606321784701170177589377067437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30303138268808115201642431739058138076587389366665844453592132607723972832511373917559544065610938882115016547806725436026273161330517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) = N3.frac (30303138268808115201642431739058138076587389366665844453592132607723972832511373917559544065610938882115016547806725436026273161330517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30488768841 : Int) * (645176664675020289958350279429710676948054808659709098850655361871533961468887012737073204389345427242864874158626129942515681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) = N3.frac (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat)) = N3.frac (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30303138268808115201642431739058138076587389366665844453592132607723972832511373917559544065610938882115016547806725436026273161330517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) - ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat))) = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30303138268808115201642431739058138076587389366665844453592132607723972832511373917559544065610938882115016547806725436026273161330517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19670642190884064007524935187240206136978870425824355745162050109458404089305896944887647639521899294508091114820906441959789216026695721 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476245201490685713966608967555242485568921054101052326867839094366623032749864182933134193716433735110344238047765490654602172307932379441551058296993341101481 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) + ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat))) = N3.frac (476245201490685713966608967555242485568921054101052326867839094366623032749864182933134193716433735110344238047765490654602172307932379441551058296993341101481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15244384421 : Int) * 1099511627776 - (30488768841 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082F02AtanUp - q11EdgeS001G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((476245201490685713966608967555242485568921054101052326867839094366623032749864182933134193716433735110344238047765490654602172307932379441551058296993341101481 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) + ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F02AtanUp - q11EdgeS001G037082F02AtanDown)) = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082F02AtanSeries.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a407777eef5d0307
  have hBridge52 : q11EdgeS001G037082F02AtanSeries.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa577f5903c40071
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) - ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat))) = q11EdgeS001G037082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanH0) + ((q11EdgeS001G037082F02AtanDown * q11EdgeS001G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F02AtanUp - q11EdgeS001G037082F02AtanDown)) = q11EdgeS001G037082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bd5d1000bdf3385b : q11EdgeS001G037082F02AtanShifted.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0dc70e192c5a4d2 : q11EdgeS001G037082F02AtanShifted.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanShifted_exact : atanS q11EdgeS001G037082F02AtanReduced = q11EdgeS001G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082F02AtanReduced q11EdgeS001G037082F02AtanRatio q11EdgeS001G037082F02AtanIndex q11EdgeS001G037082F02AtanSeries q11EdgeS001G037082F02AtanShifted
    q11EdgeS001G037082F02AtanIndex_exact q11EdgeS001G037082F02AtanRatio_exact q11EdgeS001G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02AtanSeries.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a407777eef5d0307
  have hBridge5 : q11EdgeS001G037082F02AtanSeries.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa577f5903c40071
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082F02AtanSeries.lo) = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082F02AtanSeries.hi) = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082F02AtanShifted.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5d1000bdf3385b
  have hBridge17 : q11EdgeS001G037082F02AtanShifted.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0dc70e192c5a4d2
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082F02AtanSeries.lo) = q11EdgeS001G037082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082F02AtanSeries.hi) = q11EdgeS001G037082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b909dcd928027c96 : q11EdgeS001G037082F02AtanPositive.lo = N3.frac (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1593186ea730b8a : q11EdgeS001G037082F02AtanPositive.hi = N3.frac (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F02AtanPositive_exact : atanP q11EdgeS001G037082F02AtanMagnitude = q11EdgeS001G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082F02AtanMagnitude q11EdgeS001G037082F02AtanReduced q11EdgeS001G037082F02AtanShifted q11EdgeS001G037082F02AtanPositive
    q11EdgeS001G037082F02AtanReduced_exact q11EdgeS001G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02AtanMagnitude = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (383962671661404821461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373315627242654821460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082F02AtanShifted.lo = N3.frac (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5d1000bdf3385b
  have hBridge24 : q11EdgeS001G037082F02AtanShifted.hi = N3.frac (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0dc70e192c5a4d2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (476245201506310065460940508673307379704035851461324060571877274976673113332789168485927120645135867156177015363420424444864812455524096559825896164951323432361 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F02AtanShifted.hi) = N3.frac (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (476245201490685713951462573068261756283126854006877368142365364138738278826089404348851222567668194462780749365333628197830942149520281481242020600652785396311 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F02AtanShifted.lo) = N3.frac (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082F02AtanPositive.lo = N3.frac (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b909dcd928027c96
  have hBridge46 : q11EdgeS001G037082F02AtanPositive.hi = N3.frac (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1593186ea730b8a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F02AtanShifted.hi) = q11EdgeS001G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F02AtanShifted.lo) = q11EdgeS001G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082F02AtanValue_exact : atanI q11EdgeS001G037082F02AtanArgument = q11EdgeS001G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082F02AtanArgument q11EdgeS001G037082F02AtanMagnitude q11EdgeS001G037082F02AtanPositive q11EdgeS001G037082F02AtanValue
    q11EdgeS001G037082F02AtanMagnitude_exact q11EdgeS001G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02AtanArgument = N3.frac (383962671661404821461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (383962671661404821461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383962671661404821461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F02AtanPositive.lo = N3.frac (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b909dcd928027c96
  have hBridge10 : q11EdgeS001G037082F02AtanPositive.hi = N3.frac (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1593186ea730b8a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696627868189 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221593414765416634822516235484479369805283206639406159016266977935770609475594569281017161454712504358473518872719682538796080324164367482465011889566283768901416527748661248 rfl
  have hInt13 : (505613520959356413309912980273068987753965688832310404625978463352925203176432026088468491906796239196606409828831278998564024578093048832570307800670029377006402401247124923 : Int) * 1099511627776 < ((1696627868189 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106072985084987166365804053167963305331602662169504626411010488010652383544513353662798174787110501772330238208449080569226567056078760362173173722130253831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G037082F02AtanPositive.lo) = N3.frac (1696627868189) 1099511627776 := root129_rdn_cert (1696627868189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696627868191 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221593416884424633069218170993437771441742373341279728133044072436834385325236351687640415731647049247864870224975003848200327348077147440644820267132051647319828135344603135 rfl
  have hInt17 : (505613520959654424166453158883440193607992865330779807417203815068603951182141635848183286202292814438564642584527828344842926448864260825115881310632969450816118292684513861 : Int) * 1099511627776 ≤ (1696627868191 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106072982965979168119102117659004903695143495467631057294233393509588607694871571256174920510175956882938886856193759259822320032165980403993365344564485952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G037082F02AtanPositive.hi) = N3.frac (1696627868191) 1099511627776 := root129_rup_cert (1696627868191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082F02AtanValue.lo = N3.frac (1696627868189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082F02AtanValue.hi = N3.frac (1696627868191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696627868189 : Int) * 1099511627776 = (1696627868189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082F02AtanPositive.lo) = q11EdgeS001G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696627868191 : Int) * 1099511627776 = (1696627868191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082F02AtanPositive.hi) = q11EdgeS001G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082F02 : EV := ⟨⟨((3402459208889 : Rat) / 1099511627776), ((212653700563 : Rat) / 68719476736)⟩, ⟨((1747216486025 : Rat) / 1099511627776), ((1747216486049 : Rat) / 1099511627776)⟩, ⟨((1696627868189 : Rat) / 1099511627776), ((1696627868191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082F02AtU_exact : edge q11EdgeS001G037082F02U q11EdgeS001G037082Y = q11EdgeS001G037082F02 := by
  refine q11Edge082_exact q11EdgeS001G037082F02U q11EdgeS001G037082Y q11EdgeS001G037082F02LogArgument q11EdgeS001G037082F02AtanArgument q11EdgeS001G037082F02LogValue q11EdgeS001G037082F02AtanValue q11EdgeS001G037082F02
    q11EdgeS001G037082F02LogArgument_exact q11EdgeS001G037082F02AtanArgument_exact q11EdgeS001G037082F02LogValue_exact q11EdgeS001G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F02U = N3.frac (383962671661404821461) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (383962671661404821461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383962671661404821461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082F02LogValue.lo = N3.frac (1747216486025) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082F02LogValue.hi = N3.frac (1747216486049) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747216486025 : Int) * (1099511627776 : Int) = (1747216486025 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) = N3.frac (1747216486025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747216486049 : Int) * (1099511627776 : Int) = (1747216486049 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) = N3.frac (1747216486049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082F02AtanValue.lo = N3.frac (1696627868189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082F02AtanValue.hi = N3.frac (1696627868191) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747216486025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647704858249 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (647704858249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (383962671661404821461 : Int) * (647704858249 : Int) * (86203572365554958532419256320000 : Int) = (248694487821357539208602158081789 : Int) * 78401692340371445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (248694487821357539208602158081789) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1696627868189 : Int) * (1077544654569436981655240704 : Int) = (225800903433717539001796875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.lo) = N3.frac (225800903433717539001796875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248694487821357539208602158081789 : Int) * 1077544654569436981655240704 + (225800903433717539001796875 : Int) * 86203572365554958532419256320000) * (86203572365554958532419256320000 : Int) = (266758560096054942328745908081789 : Int) * 86203572365554958532419256320000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.lo)) = N3.frac (266758560096054942328745908081789) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747216486049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647704858273 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (647704858273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (383962671661404821461 : Int) * (647704858273 : Int) * (86203572365554958532419256320000 : Int) = (248694487830572643328475873796853 : Int) * 78401692340371445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (248694487830572643328475873796853) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1696627868191 : Int) * (1077544654569436981655240704 : Int) = (225800903433983715112265625 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.hi) = N3.frac (225800903433983715112265625) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248694487830572643328475873796853 : Int) * 1077544654569436981655240704 + (225800903433983715112265625 : Int) * 86203572365554958532419256320000) * (86203572365554958532419256320000 : Int) = (266758560105291340537457123796853 : Int) * 86203572365554958532419256320000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.hi)) = N3.frac (266758560105291340537457123796853) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86203572365554958532419256320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3402459208889 : Int) * 86203572365554958532419256320000 ≤ (266758560096054942328745908081789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83502034142794193890183703691264 rfl
  have hInt80 : (266758560096054942328745908081789 : Int) * 1099511627776 < ((3402459208889 : Int)+1) * 86203572365554958532419256320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2701538222760764642235552628735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.lo))) = N3.frac (3402459208889) 1099511627776 := root129_rdn_cert (3402459208889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86203572365554958532419256320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3402459209008 : Int)-1) * 86203572365554958532419256320000 < (266758560105291340537457123796853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67007724254708461042601901948927 rfl
  have hInt84 : (266758560105291340537457123796853 : Int) * 1099511627776 ≤ (3402459209008 : Int) * 86203572365554958532419256320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19195848110846497489817354371072 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.hi))) = N3.frac (3402459209008) 1099511627776 := root129_rup_cert (3402459209008 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082F02.g.lo = N3.frac (3402459208889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3402459208889 : Int) * 1099511627776 = (3402459208889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.lo))) = q11EdgeS001G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082F02.g.hi = N3.frac (212653700563) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3402459209008 : Int) * 68719476736 = (212653700563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F02AtanValue.hi))) = q11EdgeS001G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082F02.l.lo = N3.frac (1747216486025) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747216486025 : Int) * 1099511627776 = (1747216486025 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.lo) = q11EdgeS001G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082F02.l.hi = N3.frac (1747216486049) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747216486049 : Int) * 1099511627776 = (1747216486049 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F02LogValue.hi) = q11EdgeS001G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082F02.a.lo = N3.frac (1696627868189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696627868189 : Int) * 1099511627776 = (1696627868189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082F02AtanValue.lo = q11EdgeS001G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082F02.a.hi = N3.frac (1696627868191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696627868191 : Int) * 1099511627776 = (1696627868191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082F02AtanValue.hi = q11EdgeS001G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082F02_exact : edge (q11EdgeS001G037082X + frequencyEdge 2) q11EdgeS001G037082Y = q11EdgeS001G037082F02 := by
  rw [q11EdgeS001G037082F02U_exact]
  exact q11EdgeS001G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
