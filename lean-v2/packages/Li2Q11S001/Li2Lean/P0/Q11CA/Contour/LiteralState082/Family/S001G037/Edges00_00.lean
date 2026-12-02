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
def q11EdgeS001G037082P00U : Rat := ((168358017725383347711 : Rat) / 78401692340371445000)
def q11EdgeS001G037082P00LogArgument : Rat := ((28457781687275329022423461810417528939521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082P00AtanArgument : Rat := ((56119339241794449237 : Rat) / 3549014806250000000)
theorem q11EdgeS001G037082P00U_exact : q11EdgeS001G037082X - pinnedEdge 0 = q11EdgeS001G037082P00U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (8 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (168358017725383347711 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 0) = N3.frac (168358017725383347711) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P00U = N3.frac (168358017725383347711) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168358017725383347711 : Int) * 78401692340371445000 = (168358017725383347711 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 0) = q11EdgeS001G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P00LogArgument_exact : q11EdgeS001G037082P00U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P00LogArgument := by
  have hBridge1 : q11EdgeS001G037082P00U = N3.frac (168358017725383347711) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168358017725383347711 : Int) * (168358017725383347711 : Int) * (6146825361834258508822600571388025000000 : Int) = (28344422132420493497071899310417528939521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082P00U * q11EdgeS001G037082P00U) = N3.frac (28344422132420493497071899310417528939521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00U ^ 2) = (q11EdgeS001G037082P00U * q11EdgeS001G037082P00U) := pow_two q11EdgeS001G037082P00U
  have hBridge8 : (q11EdgeS001G037082P00U ^ 2) = N3.frac (28344422132420493497071899310417528939521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28344422132420493497071899310417528939521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P00U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P00LogArgument = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 = (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P00U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P00AtanArgument_exact : q11EdgeS001G037082P00U / q11EdgeS001G037082Y = q11EdgeS001G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P00U = N3.frac (168358017725383347711) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168358017725383347711 : Int) * 15680338468074289 * (3549014806250000000 : Int) = (56119339241794449237 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P00U / q11EdgeS001G037082Y) = N3.frac (56119339241794449237) (3549014806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P00AtanArgument = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hInt10 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56119339241794449237 : Int) * 3549014806250000000 = (56119339241794449237 : Int) * 3549014806250000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P00U / q11EdgeS001G037082Y) = q11EdgeS001G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P00LogK : Int := 2
def q11EdgeS001G037082P00LogDown : Rat := ((1272594389135 : Rat) / 1099511627776)
def q11EdgeS001G037082P00LogUp : Rat := ((79537149321 : Rat) / 68719476736)
def q11EdgeS001G037082P00LogY : Rat := ((173082761359 : Rat) / 2372106016911)
theorem q11EdgeS001G037082P00LogK_exact : logRed q11EdgeS001G037082P00LogArgument = q11EdgeS001G037082P00LogK := by
  have hBridge1 : q11EdgeS001G037082P00LogArgument = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2253068239143367861373090175795691442881 : Int) * 28457781687275329022423461810417528939521 + (-10430965628888912846646841608604424374811 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P00LogArgument.num = (28457781687275329022423461810417528939521 : Int) ∧ q11EdgeS001G037082P00LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (2253068239143367861373090175795691442881) (-10430965628888912846646841608604424374811) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28457781687275329022423461810417528939521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28457781687275329022423461810417528939521 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28457781687275329022423461810417528939521 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28457781687275329022423461810417528939521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P00LogArgument / pow2z (2 : Int)) = N3.frac (28457781687275329022423461810417528939521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24587301447337034035290402285552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24587301447337034035290402285552099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28457781687275329022423461810417528939521 : Int) * 3 ≤ (4 : Int) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12975860727522149073891223710955813181437 rfl
  have hBridge42 : (q11EdgeS001G037082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24587301447337034035290402285552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24587301447337034035290402285552099999999 rfl
  have hInt45 : (2 : Int) * 24587301447337034035290402285552100000000 ≤ (28457781687275329022423461810417528939521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36198742167151918996689580860148386818563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28457781687275329022423461810417528939521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G037082P00LogDown_exact : rdn (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK) = q11EdgeS001G037082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogArgument = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28457781687275329022423461810417528939521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK) = N3.frac (28457781687275329022423461810417528939521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272594389135 : Int) * 24587301447337034035290402285552100000000 ≤ (28457781687275329022423461810417528939521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18166599127701770634566622779888267735296 rfl
  have hInt18 : (28457781687275329022423461810417528939521 : Int) * 1099511627776 < ((1272594389135 : Int)+1) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6420702319635263400723779505663832264703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK)) = N3.frac (1272594389135) 1099511627776 := root129_rdn_cert (1272594389135 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P00LogDown = N3.frac (1272594389135) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272594389135 : Int) * 1099511627776 = (1272594389135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK)) = q11EdgeS001G037082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P00LogUp_exact : rup (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK) = q11EdgeS001G037082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogArgument = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28457781687275329022423461810417528939521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (28457781687275329022423461810417528939521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK) = N3.frac (28457781687275329022423461810417528939521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272594389136 : Int)-1) * 24587301447337034035290402285552100000000 < (28457781687275329022423461810417528939521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18166599127701770634566622779888267735295 rfl
  have hInt18 : (28457781687275329022423461810417528939521 : Int) * 1099511627776 ≤ (1272594389136 : Int) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6420702319635263400723779505663832264704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK)) = N3.frac (1272594389136) 1099511627776 := root129_rup_cert (1272594389136 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P00LogUp = N3.frac (79537149321) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272594389136 : Int) * 68719476736 = (79537149321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P00LogArgument / pow2z q11EdgeS001G037082P00LogK)) = q11EdgeS001G037082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P00LogY_exact : logCoordinate q11EdgeS001G037082P00LogDown = q11EdgeS001G037082P00LogY := by
  have hBridge1 : q11EdgeS001G037082P00LogDown = N3.frac (1272594389135) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1272594389135 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (173082761359 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P00LogDown - (1 : Rat)) = N3.frac (173082761359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1272594389135 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2372106016911 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P00LogDown + (1 : Rat)) = N3.frac (2372106016911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173082761359 : Int) * 1099511627776 * (2372106016911 : Int) = (173082761359 : Int) * 1099511627776 * (2372106016911 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P00LogDown - (1 : Rat)) / (q11EdgeS001G037082P00LogDown + (1 : Rat))) = N3.frac (173082761359) (2372106016911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P00LogDown = ((q11EdgeS001G037082P00LogDown - (1 : Rat)) / (q11EdgeS001G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P00LogDown = N3.frac (173082761359) (2372106016911) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt23 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173082761359 : Int) * 2372106016911 = (173082761359 : Int) * 2372106016911 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P00LogDown = q11EdgeS001G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P00LogH0 : Rat := ((725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084 : Rat) / 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795)
def q11EdgeS001G037082P00LogH1 : Rat := ((43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569 : Rat) / 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395)
def q11EdgeS001G037082P00LogH2 : Rat := ((4590175774986754169525452600528967096442460275274060412396713521081110577184 : Rat) / 22863570097018127779350760841269838618396000899245509741766571636944689929995)
def q11EdgeS001G037082P00LogH3 : Rat := ((116576300765741088760017988584103403747236134116477 : Rat) / 812654324779382578821877166481297842012329926489519)
def q11EdgeS001G037082P00LogH4 : Rat := ((2302421307060591573686780 : Rat) / 20631918836706354532600377)
def q11EdgeS001G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P00LogP1 : Rat := ((29957642279656543526881 : Rat) / 5626886955465369417981921)
def q11EdgeS001G037082P00LogP2 : Rat := ((897460330955865306079219086606287342369588161 : Rat) / 31661856809586334239813396096673941896584282850241)
def q11EdgeS001G037082P00LogP3 : Rat := ((26885795554957984747349642742226713384096505616620096674018402855841 : Rat) / 178157689067673722955979954607297443779709097916198777208570688080088492961)
def q11EdgeS001G037082P00LogP4 : Rat := ((805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921 : Rat) / 1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081)
def q11EdgeS001G037082P00LogP5 : Rat := ((24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401 : Rat) / 5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601)
def q11EdgeS001G037082P00LogP6 : Rat := ((722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281 : Rat) / 31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521)
theorem q11EdgeS001G037082P00LogH6_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 6 0 = q11EdgeS001G037082P00LogH6 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P00LogH5_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 5 1 = q11EdgeS001G037082P00LogH5 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5626886955465369417981921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH6)) = q11EdgeS001G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 5 0 q11EdgeS001G037082P00LogH6 q11EdgeS001G037082P00LogH5 q11EdgeS001G037082P00LogH6_exact hBridge32
theorem q11EdgeS001G037082P00LogH4_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 4 2 = q11EdgeS001G037082P00LogH4 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH4 = N3.frac (2302421307060591573686780) (20631918836706354532600377) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61895756510119063597801131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (1 : Int) * (61895756510119063597801131 : Int) = (29957642279656543526881 : Int) * 5626886955465369417981921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH5) = N3.frac (29957642279656543526881) (61895756510119063597801131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61895756510119063597801131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20631918836706354532600377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61895756510119063597801131 + (29957642279656543526881 : Int) * 9) * (20631918836706354532600377 : Int) = (2302421307060591573686780 : Int) * 9 * 61895756510119063597801131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH5)) = N3.frac (2302421307060591573686780) (20631918836706354532600377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20631918836706354532600377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20631918836706354532600377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2302421307060591573686780 : Int) * 20631918836706354532600377 = (2302421307060591573686780 : Int) * 20631918836706354532600377 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH5)) = q11EdgeS001G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 4 1 q11EdgeS001G037082P00LogH5 q11EdgeS001G037082P00LogH4 q11EdgeS001G037082P00LogH5_exact hBridge32
theorem q11EdgeS001G037082P00LogH3_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 3 3 = q11EdgeS001G037082P00LogH3 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH3 = N3.frac (116576300765741088760017988584103403747236134116477) (812654324779382578821877166481297842012329926489519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH4 = N3.frac (2302421307060591573686780) (20631918836706354532600377) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20631918836706354532600377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116093474968483225545982452354471120287475703784217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (2302421307060591573686780 : Int) * (116093474968483225545982452354471120287475703784217 : Int) = (68975113893980459147933747090326208537204333180 : Int) * 5626886955465369417981921 * 20631918836706354532600377 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH4) = N3.frac (68975113893980459147933747090326208537204333180) (116093474968483225545982452354471120287475703784217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116093474968483225545982452354471120287475703784217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (812654324779382578821877166481297842012329926489519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116093474968483225545982452354471120287475703784217 + (68975113893980459147933747090326208537204333180 : Int) * 7) * (812654324779382578821877166481297842012329926489519 : Int) = (116576300765741088760017988584103403747236134116477 : Int) * 7 * 116093474968483225545982452354471120287475703784217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH4)) = N3.frac (116576300765741088760017988584103403747236134116477) (812654324779382578821877166481297842012329926489519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (812654324779382578821877166481297842012329926489519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (812654324779382578821877166481297842012329926489519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116576300765741088760017988584103403747236134116477 : Int) * 812654324779382578821877166481297842012329926489519 = (116576300765741088760017988584103403747236134116477 : Int) * 812654324779382578821877166481297842012329926489519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH4)) = q11EdgeS001G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 3 2 q11EdgeS001G037082P00LogH4 q11EdgeS001G037082P00LogH3 q11EdgeS001G037082P00LogH4_exact hBridge32
theorem q11EdgeS001G037082P00LogH2_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 2 4 = q11EdgeS001G037082P00LogH2 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH2 = N3.frac (4590175774986754169525452600528967096442460275274060412396713521081110577184) (22863570097018127779350760841269838618396000899245509741766571636944689929995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH3 = N3.frac (116576300765741088760017988584103403747236134116477) (812654324779382578821877166481297842012329926489519) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (812654324779382578821877166481297842012329926489519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4572714019403625555870152168253967723679200179849101948353314327388937985999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (116576300765741088760017988584103403747236134116477 : Int) * (4572714019403625555870152168253967723679200179849101948353314327388937985999 : Int) = (3492351116625722731060086454999874552652019084991692808679838738434518237 : Int) * 5626886955465369417981921 * 812654324779382578821877166481297842012329926489519 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH3) = N3.frac (3492351116625722731060086454999874552652019084991692808679838738434518237) (4572714019403625555870152168253967723679200179849101948353314327388937985999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4572714019403625555870152168253967723679200179849101948353314327388937985999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22863570097018127779350760841269838618396000899245509741766571636944689929995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4572714019403625555870152168253967723679200179849101948353314327388937985999 + (3492351116625722731060086454999874552652019084991692808679838738434518237 : Int) * 5) * (22863570097018127779350760841269838618396000899245509741766571636944689929995 : Int) = (4590175774986754169525452600528967096442460275274060412396713521081110577184 : Int) * 5 * 4572714019403625555870152168253967723679200179849101948353314327388937985999 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH3)) = N3.frac (4590175774986754169525452600528967096442460275274060412396713521081110577184) (22863570097018127779350760841269838618396000899245509741766571636944689929995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22863570097018127779350760841269838618396000899245509741766571636944689929995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22863570097018127779350760841269838618396000899245509741766571636944689929995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4590175774986754169525452600528967096442460275274060412396713521081110577184 : Int) * 22863570097018127779350760841269838618396000899245509741766571636944689929995 = (4590175774986754169525452600528967096442460275274060412396713521081110577184 : Int) * 22863570097018127779350760841269838618396000899245509741766571636944689929995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH3)) = q11EdgeS001G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 2 3 q11EdgeS001G037082P00LogH3 q11EdgeS001G037082P00LogH2 q11EdgeS001G037082P00LogH3_exact hBridge32
theorem q11EdgeS001G037082P00LogH1_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 1 5 = q11EdgeS001G037082P00LogH1 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH1 = N3.frac (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569) (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH2 = N3.frac (4590175774986754169525452600528967096442460275274060412396713521081110577184) (22863570097018127779350760841269838618396000899245509741766571636944689929995) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22863570097018127779350760841269838618396000899245509741766571636944689929995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (4590175774986754169525452600528967096442460275274060412396713521081110577184 : Int) * (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) = (137510843867798427566268763235735855273033599697030505459625130441798835644585463444748736929283104 : Int) * 5626886955465369417981921 * 22863570097018127779350760841269838618396000899245509741766571636944689929995 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH2) = N3.frac (137510843867798427566268763235735855273033599697030505459625130441798835644585463444748736929283104) (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 + (137510843867798427566268763235735855273033599697030505459625130441798835644585463444748736929283104 : Int) * 3) * (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) = (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569 : Int) * 3 * 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH2)) = N3.frac (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569) (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569 : Int) * 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 = (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569 : Int) * 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH2)) = q11EdgeS001G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 1 4 q11EdgeS001G037082P00LogH2 q11EdgeS001G037082P00LogH1 q11EdgeS001G037082P00LogH2_exact hBridge32
theorem q11EdgeS001G037082P00LogH0_exact : hsum (q11EdgeS001G037082P00LogY ^ 2) 0 6 = q11EdgeS001G037082P00LogH0 := by
  have hBridge1 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt2 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge6 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge8 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P00LogH0 = N3.frac (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084) (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P00LogH1 = N3.frac (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569) (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395) := rfl
  have hInt19 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29957642279656543526881 : Int) * (43021085621960929730629633337705131127020944685590491081425998065901416164820448302615719018151156569 : Int) * (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) = (1288810293545180974668950093240436509850390354340510963123933905943496693666191494947478212274856310586029647540780491231289 : Int) * 5626886955465369417981921 * 128650724334279393909190093723408185815243733257680381727899118806378851987527588517512910843665620395 := rfl
  have hBridge23 : ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH1) = N3.frac (1288810293545180974668950093240436509850390354340510963123933905943496693666191494947478212274856310586029647540780491231289) (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 + (1288810293545180974668950093240436509850390354340510963123933905943496693666191494947478212274856310586029647540780491231289 : Int) * 1) * (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) = (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084 : Int) * 1 * 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH1)) = N3.frac (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084) (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084 : Int) * 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 = (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084 : Int) * 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P00LogY ^ 2) * q11EdgeS001G037082P00LogH1)) = q11EdgeS001G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 0 5 q11EdgeS001G037082P00LogH1 q11EdgeS001G037082P00LogH0 q11EdgeS001G037082P00LogH1_exact hBridge32
theorem q11EdgeS001G037082P00LogP0_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P00LogP0 := by
  have hBridge1 : q11EdgeS001G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P00LogP1_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P00LogP1 := by
  have hBridge1 : q11EdgeS001G037082P00LogP1 = N3.frac (29957642279656543526881) (5626886955465369417981921) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29957642279656543526881 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 1 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP0 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29957642279656543526881 : Int) * 5626886955465369417981921 = (29957642279656543526881 : Int) * 5626886955465369417981921 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP0 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 0 q11EdgeS001G037082P00LogP0 q11EdgeS001G037082P00LogP1 q11EdgeS001G037082P00LogP0_exact hBridge19
theorem q11EdgeS001G037082P00LogP2_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P00LogP2 := by
  have hBridge1 : q11EdgeS001G037082P00LogP2 = N3.frac (897460330955865306079219086606287342369588161) (31661856809586334239813396096673941896584282850241) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP1 = N3.frac (29957642279656543526881) (5626886955465369417981921) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31661856809586334239813396096673941896584282850241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29957642279656543526881 : Int) * (29957642279656543526881 : Int) * (31661856809586334239813396096673941896584282850241 : Int) = (897460330955865306079219086606287342369588161 : Int) * 5626886955465369417981921 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP1 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (897460330955865306079219086606287342369588161) (31661856809586334239813396096673941896584282850241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31661856809586334239813396096673941896584282850241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31661856809586334239813396096673941896584282850241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897460330955865306079219086606287342369588161 : Int) * 31661856809586334239813396096673941896584282850241 = (897460330955865306079219086606287342369588161 : Int) * 31661856809586334239813396096673941896584282850241 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP1 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 1 q11EdgeS001G037082P00LogP1 q11EdgeS001G037082P00LogP2 q11EdgeS001G037082P00LogP1_exact hBridge19
theorem q11EdgeS001G037082P00LogP3_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P00LogP3 := by
  have hBridge1 : q11EdgeS001G037082P00LogP3 = N3.frac (26885795554957984747349642742226713384096505616620096674018402855841) (178157689067673722955979954607297443779709097916198777208570688080088492961) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP2 = N3.frac (897460330955865306079219086606287342369588161) (31661856809586334239813396096673941896584282850241) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (31661856809586334239813396096673941896584282850241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178157689067673722955979954607297443779709097916198777208570688080088492961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897460330955865306079219086606287342369588161 : Int) * (29957642279656543526881 : Int) * (178157689067673722955979954607297443779709097916198777208570688080088492961 : Int) = (26885795554957984747349642742226713384096505616620096674018402855841 : Int) * 31661856809586334239813396096673941896584282850241 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP2 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (26885795554957984747349642742226713384096505616620096674018402855841) (178157689067673722955979954607297443779709097916198777208570688080088492961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178157689067673722955979954607297443779709097916198777208570688080088492961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178157689067673722955979954607297443779709097916198777208570688080088492961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26885795554957984747349642742226713384096505616620096674018402855841 : Int) * 178157689067673722955979954607297443779709097916198777208570688080088492961 = (26885795554957984747349642742226713384096505616620096674018402855841 : Int) * 178157689067673722955979954607297443779709097916198777208570688080088492961 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP2 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 2 q11EdgeS001G037082P00LogP2 q11EdgeS001G037082P00LogP3 q11EdgeS001G037082P00LogP2_exact hBridge19
theorem q11EdgeS001G037082P00LogP4_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P00LogP4 := by
  have hBridge1 : q11EdgeS001G037082P00LogP4 = N3.frac (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921) (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP3 = N3.frac (26885795554957984747349642742226713384096505616620096674018402855841) (178157689067673722955979954607297443779709097916198777208570688080088492961) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (178157689067673722955979954607297443779709097916198777208570688080088492961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26885795554957984747349642742226713384096505616620096674018402855841 : Int) * (29957642279656543526881 : Int) * (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 : Int) = (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921 : Int) * 178157689067673722955979954607297443779709097916198777208570688080088492961 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP3 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921) (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921 : Int) * 1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 = (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921 : Int) * 1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP3 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 3 q11EdgeS001G037082P00LogP3 q11EdgeS001G037082P00LogP4 q11EdgeS001G037082P00LogP3_exact hBridge19
theorem q11EdgeS001G037082P00LogP5_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P00LogP5 := by
  have hBridge1 : q11EdgeS001G037082P00LogP5 = N3.frac (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401) (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP4 = N3.frac (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921) (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (805435045639411286972492418581873625641861513629107019815844570139259903671311532751361921 : Int) * (29957642279656543526881 : Int) * (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 : Int) = (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401 : Int) * 1002473176630748523967715016026557292066834285124782195282330795893861184318396793642957746833758081 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP4 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401) (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401 : Int) * 5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 = (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401 : Int) * 5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP4 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 4 q11EdgeS001G037082P00LogP4 q11EdgeS001G037082P00LogP5 q11EdgeS001G037082P00LogP4_exact hBridge19
theorem q11EdgeS001G037082P00LogP6_exact : (q11EdgeS001G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P00LogP6 := by
  have hBridge1 : q11EdgeS001G037082P00LogP6 = N3.frac (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281) (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521) := rfl
  have hBridge2 : q11EdgeS001G037082P00LogP5 = N3.frac (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401) (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601) := rfl
  have hBridge3 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hInt4 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge8 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge10 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge9.trans hBridge8
  have hInt11 : (5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24128934976764325324814599075036741931890426043594213617403067061024963157198092767411964273271727056269423298401 : Int) * (29957642279656543526881 : Int) * (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 : Int) = (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281 : Int) * 5640803240787490080150579393780358445524322146893442040938099347964464753482131195323463799474462950415079662802759345653601 * 5626886955465369417981921 := rfl
  have hBridge15 : (q11EdgeS001G037082P00LogP5 * (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281) (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281 : Int) * 31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 = (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281 : Int) * 31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 := rfl
  have hBridge19 : (q11EdgeS001G037082P00LogP5 * (q11EdgeS001G037082P00LogY ^ 2)) = q11EdgeS001G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00LogY ^ 2) 5 q11EdgeS001G037082P00LogP5 q11EdgeS001G037082P00LogP6 q11EdgeS001G037082P00LogP5_exact hBridge19
def q11EdgeS001G037082P00LogPositive : QI := ⟨((1684986063681 : Rat) / 1099511627776), ((1684986063683 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P00LogPositive_exact : logPos q11EdgeS001G037082P00LogArgument q11EdgeS001G037082P00LogK = q11EdgeS001G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P00LogArgument q11EdgeS001G037082P00LogK q11EdgeS001G037082P00LogDown q11EdgeS001G037082P00LogUp q11EdgeS001G037082P00LogY q11EdgeS001G037082P00LogH0 q11EdgeS001G037082P00LogP6 q11EdgeS001G037082P00LogPositive
    q11EdgeS001G037082P00LogDown_exact q11EdgeS001G037082P00LogUp_exact q11EdgeS001G037082P00LogY_exact q11EdgeS001G037082P00LogH0_exact q11EdgeS001G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00LogDown = N3.frac (1272594389135) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P00LogUp = N3.frac (79537149321) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G037082P00LogY = N3.frac (173082761359) (2372106016911) := rfl
  have hBridge7 : q11EdgeS001G037082P00LogH0 = N3.frac (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084) (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795) := rfl
  have hBridge8 : q11EdgeS001G037082P00LogP6 = N3.frac (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281) (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1272594389135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272594389134 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2372106016911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372106016910 rfl
  have hInt15 : (0 : Int) * 2372106016911 ≤ (173082761359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173082761359 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G037082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173082761359 : Int) * (725191892861273074593993305628386437018805065872332239550180016894716473390539694894791999144830934947187919707228229850110084 : Int) * (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) = (125518215331589223262884349132921561214758120611721156178825829369678799591820855619691954199927304791864979974813836854494604008851444156 : Int) * 2372106016911 * 723903082567727893619324355535146000508954675517991728587056082988772976696873503399844520932556078636601890059687449358878795 := rfl
  have hBridge21 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0) = N3.frac (125518215331589223262884349132921561214758120611721156178825829369678799591820855619691954199927304791864979974813836854494604008851444156) (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (125518215331589223262884349132921561214758120611721156178825829369678799591820855619691954199927304791864979974813836854494604008851444156 : Int) * (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) = (251036430663178446525768698265843122429516241223442312357651658739357599183641711239383908399854609583729959949627673708989208017702888312 : Int) * 1 * 1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) = N3.frac (251036430663178446525768698265843122429516241223442312357651658739357599183641711239383908399854609583729959949627673708989208017702888312) (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75291029670519552093457672872470468586979842736171182976031183507692801282973006387745333597237347049477043352018598637975835303642744639289284430616331491127631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173082761359 : Int) * (722846002622998531039103411021049236361375388551523472786770692037607236160886795633194694970885868762894875181510549810771104627817281 : Int) * (75291029670519552093457672872470468586979842736171182976031183507692801282973006387745333597237347049477043352018598637975835303642744639289284430616331491127631 : Int) = (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 2372106016911 * 31740162173933909180307007665044758524032202328337186197210844594069661453856177397461798768166712651546670216977174965484185555932021040764146547521 := rfl
  have hBridge31 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) = N3.frac (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879) (75291029670519552093457672872470468586979842736171182976031183507692801282973006387745333597237347049477043352018598637975835303642744639289284430616331491127631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2372106016911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (173082761359 : Int) * (173082761359 : Int) * (5626886955465369417981921 : Int) = (29957642279656543526881 : Int) * 2372106016911 * 2372106016911 := rfl
  have hBridge36 : (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) = N3.frac (29957642279656543526881) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G037082P00LogY ^ 2) = (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogY) := pow_two q11EdgeS001G037082P00LogY
  have hBridge38 : (q11EdgeS001G037082P00LogY ^ 2) = N3.frac (29957642279656543526881) (5626886955465369417981921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5626886955465369417981921 - (29957642279656543526881 : Int) * 1) * (5626886955465369417981921 : Int) = (5596929313185712874455040 : Int) * 1 * 5626886955465369417981921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2)) = N3.frac (5596929313185712874455040) (5626886955465369417981921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75291029670519552093457672872470468586979842736171182976031183507692801282973006387745333597237347049477043352018598637975835303642744639289284430616331491127631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5626886955465369417981921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74890178942294839048416246132168731383959833137856611408822296833567269904181599692954306742956878780936709021283369357613012968268568052789889053017995938365440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5596929313185712874455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 5626886955465369417981921 * (74890178942294839048416246132168731383959833137856611408822296833567269904181599692954306742956878780936709021283369357613012968268568052789889053017995938365440 : Int) = (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 75291029670519552093457672872470468586979842736171182976031183507692801282973006387745333597237347049477043352018598637975835303642744639289284430616331491127631 * (5596929313185712874455040 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))) = N3.frac (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879) (74890178942294839048416246132168731383959833137856611408822296833567269904181599692954306742956878780936709021283369357613012968268568052789889053017995938365440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74890178942294839048416246132168731383959833137856611408822296833567269904181599692954306742956878780936709021283369357613012968268568052789889053017995938365440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * (37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 : Int) = (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 1 * 74890178942294839048416246132168731383959833137856611408822296833567269904181599692954306742956878780936709021283369357613012968268568052789889053017995938365440 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2)))) = N3.frac (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879) (37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G037082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G037082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G037082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G037082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79537149321 : Int) * 1099511627776 - (1272594389135 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272594389135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1272594389135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1272594389135 : Int) = (1 : Int) * 1099511627776 * (1272594389135 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) / q11EdgeS001G037082P00LogDown) = N3.frac (1) (1272594389135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((251036430663178446525768698265843122429516241223442312357651658739357599183641711239383908399854609583729959949627673708989208017702888312 : Int) * 37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 - (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245) * (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) = (421509947236867218634353824588228404322815462206467826410612408813333520226939057917811583382023943993469371378386576597971459931316279215122660204109466093792061 : Int) * 1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 * 37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) = N3.frac (421509947236867218634353824588228404322815462206467826410612408813333520226939057917811583382023943993469371378386576597971459931316279215122660204109466093792061) (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G037082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((421509947236867218634353824588228404322815462206467826410612408813333520226939057917811583382023943993469371378386576597971459931316279215122660204109466093792061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) * (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Int) = (421388007060903476804462484339677280981210286498792429642568966717634595263051406249310809027606912916796568764711405942350945294559609572984742626860400706216584082642496898221 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogK : Rat) * L2.lo)) = N3.frac (421388007060903476804462484339677280981210286498792429642568966717634595263051406249310809027606912916796568764711405942350945294559609572984742626860400706216584082642496898221) (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((251036430663178446525768698265843122429516241223442312357651658739357599183641711239383908399854609583729959949627673708989208017702888312 : Int) * 37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 + (125112182171303542792848689987079155502925121861679237916239562382200454709806324578394440688430636275913526235045482302038577710069318960379244879 : Int) * 1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245) * (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) = (421509947236886485910408205333818503021073472396415276879379107415972621119545916787836893556009016737335389696373067281011656935590793156090010879229364497503427 : Int) * 1717174857819327772124607428707447215138148454131213805016485378929871730083653627576619403166012562960811008845499519548266999000269302245 * 37445089471147419524208123066084365691979916568928305704411148416783634952090799846477153371478439390468354510641684678806506484134284026394944526508997969182720 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) = N3.frac (421509947236886485910408205333818503021073472396415276879379107415972621119545916787836893556009016737335389696373067281011656935590793156090010879229364497503427) (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272594389135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((421509947236886485910408205333818503021073472396415276879379107415972621119545916787836893556009016737335389696373067281011656935590793156090010879229364497503427 : Int) * 1272594389135 + (1 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) * (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) = (421509947239152150378124545862349875875285200987467449289998966171145851335747941714511089526456380035896535393645435679131036029067202332414789277437880914891971 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 * 1272594389135 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) / q11EdgeS001G037082P00LogDown)) = N3.frac (421509947239152150378124545862349875875285200987467449289998966171145851335747941714511089526456380035896535393645435679131036029067202332414789277437880914891971) (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G037082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((421509947239152150378124545862349875875285200987467449289998966171145851335747941714511089526456380035896535393645435679131036029067202332414789277437880914891971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440) * (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Int) = (421388007061121384876889973148564588544915520047259742950898688598492758160856448578420400123250377884408324673149758407722239572932349608788378326312333094633325592755486866259 : Int) * 2883271889278351303364025476088496158282453575807479539239658428092339891310991588178740809603839833066063297319409720268100999278339870032410728541192843627069440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) / q11EdgeS001G037082P00LogDown)) + ((q11EdgeS001G037082P00LogK : Rat) * L2.hi)) = N3.frac (421388007061121384876889973148564588544915520047259742950898688598492758160856448578420400123250377884408324673149758407722239572932349608788378326312333094633325592755486866259) (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684986063681 : Int) * 274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 ≤ (421388007060903476804462484339677280981210286498792429642568966717634595263051406249310809027606912916796568764711405942350945294559609572984742626860400706216584082642496898221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206538052867322965102831397384506590615891799042363804128819343820375302521875820497693986195629582216128612281111409525144233936316320374917443420549935048623472036002708586496 rfl
  have hInt114 : (421388007060903476804462484339677280981210286498792429642568966717634595263051406249310809027606912916796568764711405942350945294559609572984742626860400706216584082642496898221 : Int) * 1099511627776 < ((1684986063681 : Int)+1) * 274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68432181934765896683441173806184037272068022258856092115197153609695564187927912200626479808154581551310590725576681778500041660144009637633933736775127095376527963997291413503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogK : Rat) * L2.lo))) = N3.frac (1684986063681) 1099511627776 := root129_rdn_cert (1684986063681 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684986063683 : Int)-1) * 274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 < (421388007061121384876889973148564588544915520047259742950898688598492758160856448578420400123250377884408324673149758407722239572932349608788378326312333094633325592755486866259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171160277485512827304265740909314119453472223312144192828525869932895664591940902064074988867478276529327942622437762459026627571595998565664557720011818138785437475822301609983 rfl
  have hInt118 : (421388007061121384876889973148564588544915520047259742950898688598492758160856448578420400123250377884408324673149758407722239572932349608788378326312333094633325592755486866259 : Int) * 1099511627776 ≤ (1684986063683 : Int) * 274970234802088861786272571190690627887959821301219896244016497430070866709803732698320466003784163767439203006688091303644275596460330012551377157325062144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103809957316576034482006830281376508434487597989075703415490627497175202117862830634245477136305887238111260384250328844617648024864331446886819437313244005214562524177698390016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) / q11EdgeS001G037082P00LogDown)) + ((q11EdgeS001G037082P00LogK : Rat) * L2.hi))) = N3.frac (1684986063683) 1099511627776 := root129_rup_cert (1684986063683 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G037082P00LogPositive.lo = N3.frac (1684986063681) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G037082P00LogPositive.hi = N3.frac (1684986063683) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684986063681 : Int) * 1099511627776 = (1684986063681 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogK : Rat) * L2.lo))) = q11EdgeS001G037082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684986063683 : Int) * 1099511627776 = (1684986063683 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P00LogY * q11EdgeS001G037082P00LogP6) / ((1 : Rat) - (q11EdgeS001G037082P00LogY ^ 2))))) + ((q11EdgeS001G037082P00LogUp - q11EdgeS001G037082P00LogDown) / q11EdgeS001G037082P00LogDown)) + ((q11EdgeS001G037082P00LogK : Rat) * L2.hi))) = q11EdgeS001G037082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G037082P00LogValue : QI := ⟨((1684986063681 : Rat) / 1099511627776), ((1684986063683 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P00LogValue_exact : logI q11EdgeS001G037082P00LogArgument = q11EdgeS001G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P00LogArgument q11EdgeS001G037082P00LogK q11EdgeS001G037082P00LogPositive q11EdgeS001G037082P00LogValue q11EdgeS001G037082P00LogK_exact q11EdgeS001G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00LogArgument = N3.frac (28457781687275329022423461810417528939521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (28457781687275329022423461810417528939521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28457781687275329022423461810417528939520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P00LogPositive.lo = N3.frac (1684986063681) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082P00LogPositive.hi = N3.frac (1684986063683) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P00LogValue.lo = N3.frac (1684986063681) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082P00LogValue.hi = N3.frac (1684986063683) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684986063681 : Int) * 1099511627776 = (1684986063681 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082P00LogPositive.lo = q11EdgeS001G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684986063683 : Int) * 1099511627776 = (1684986063683 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P00LogPositive.hi = q11EdgeS001G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P00AtanMagnitude : Rat := ((56119339241794449237 : Rat) / 3549014806250000000)
def q11EdgeS001G037082P00AtanReduced : Rat := ((3549014806250000000 : Rat) / 56119339241794449237)
def q11EdgeS001G037082P00AtanRatio : Rat := ((3549014806250000000 : Rat) / 56119339241794449237)
def q11EdgeS001G037082P00AtanDown : Rat := ((69533659863 : Rat) / 1099511627776)
def q11EdgeS001G037082P00AtanUp : Rat := ((8691707483 : Rat) / 137438953472)
def q11EdgeS001G037082P00AtanIndex : Nat := 0
theorem q11EdgeS001G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P00AtanArgument = q11EdgeS001G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P00AtanArgument = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (0 : Int) * 3549014806250000000 ≤ (56119339241794449237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56119339241794449237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P00AtanMagnitude = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56119339241794449237 : Int) * 3549014806250000000 = (56119339241794449237 : Int) * 3549014806250000000 := rfl
  have hBridge11 : q11EdgeS001G037082P00AtanArgument = q11EdgeS001G037082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P00AtanMagnitude = q11EdgeS001G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P00AtanMagnitude = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (1 : Int) * 3549014806250000000 < (56119339241794449237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52570324435544449236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3549014806250000000 * (56119339241794449237 : Int) = (3549014806250000000 : Int) * 1 * (56119339241794449237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P00AtanMagnitude) = N3.frac (3549014806250000000) (56119339241794449237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P00AtanReduced = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hInt14 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3549014806250000000 : Int) * 56119339241794449237 = (3549014806250000000 : Int) * 56119339241794449237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P00AtanMagnitude) = q11EdgeS001G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P00AtanIndex_exact : atIdx q11EdgeS001G037082P00AtanReduced = q11EdgeS001G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P00AtanReduced = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56119339241794449237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56119339241794449236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3549014806250000000 : Int) * 8 < (1 : Int) * 56119339241794449237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27727220791794449236 rfl
  have hBridge13 : q11EdgeS001G037082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P00AtanIndex]
theorem q11EdgeS001G037082P00AtanRatio_exact : (q11EdgeS001G037082P00AtanReduced - (q11EdgeS001G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P00AtanReduced * ((q11EdgeS001G037082P00AtanIndex : Rat) / 4)) = q11EdgeS001G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P00AtanReduced = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3549014806250000000 : Int) * 1 - (0 : Int) * 56119339241794449237) * (56119339241794449237 : Int) = (3549014806250000000 : Int) * 56119339241794449237 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P00AtanReduced - ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3549014806250000000) (56119339241794449237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3549014806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56119339241794449237 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P00AtanReduced * ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P00AtanReduced * ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3549014806250000000 : Int) * 1 * (56119339241794449237 : Int) = (3549014806250000000 : Int) * 56119339241794449237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P00AtanReduced - ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P00AtanReduced * ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3549014806250000000) (56119339241794449237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P00AtanRatio = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hInt35 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56119339241794449237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3549014806250000000 : Int) * 56119339241794449237 = (3549014806250000000 : Int) * 56119339241794449237 := rfl
  have hBridge38 : ((q11EdgeS001G037082P00AtanReduced - ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P00AtanReduced * ((q11EdgeS001G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P00AtanDown_exact : rdn q11EdgeS001G037082P00AtanRatio = q11EdgeS001G037082P00AtanDown := by
  have hBridge1 : q11EdgeS001G037082P00AtanRatio = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hInt2 : 0 < (56119339241794449237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69533659863 : Int) * 56119339241794449237 ≤ (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45819211393022125469 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 < ((69533659863 : Int)+1) * 56119339241794449237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10300127848772323767 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P00AtanRatio) = N3.frac (69533659863) 1099511627776 := root129_rdn_cert (69533659863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69533659863 : Int) * 1099511627776 = (69533659863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P00AtanRatio) = q11EdgeS001G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P00AtanUp_exact : rup q11EdgeS001G037082P00AtanRatio = q11EdgeS001G037082P00AtanUp := by
  have hBridge1 : q11EdgeS001G037082P00AtanRatio = N3.frac (3549014806250000000) (56119339241794449237) := rfl
  have hInt2 : 0 < (56119339241794449237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69533659864 : Int)-1) * 56119339241794449237 < (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45819211393022125468 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 ≤ (69533659864 : Int) * 56119339241794449237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10300127848772323768 rfl
  have hBridge5 : (rup q11EdgeS001G037082P00AtanRatio) = N3.frac (69533659864) 1099511627776 := root129_rup_cert (69533659864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P00AtanUp = N3.frac (8691707483) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69533659864 : Int) * 137438953472 = (8691707483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P00AtanRatio) = q11EdgeS001G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P00AtanH0 : Rat := ((992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G037082P00AtanH1 : Rat := ((820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G037082P00AtanH2 : Rat := ((135659784769565250024468813060621731003892017993179857327187069773755460557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G037082P00AtanH3 : Rat := ((16026673812210419335530496231184873785657100787431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G037082P00AtanH4 : Rat := ((13254669647075430527159015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P00AtanP1 : Rat := ((4834929853943377178769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082P00AtanP2 : Rat := ((23376546692552926578428272283336157784355361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082P00AtanP3 : Rat := ((113023963485925458164742377379686523426778693601345331345520530609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082P00AtanP4 : Rat := ((546462935269107170820058341809726688296062760517448933599990502333501031388686329440321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082P00AtanP5 : Rat := ((2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082P00AtanP6 : Rat := ((12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082P00AtanH6_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 6 0 = q11EdgeS001G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P00AtanH5_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 5 1 = q11EdgeS001G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4834929853943377178769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH6)) = q11EdgeS001G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 5 0 q11EdgeS001G037082P00AtanH6 q11EdgeS001G037082P00AtanH5 q11EdgeS001G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53fa4729325dfd03 : q11EdgeS001G037082P00AtanH4 = N3.frac (13254669647075430527159015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanH4_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 4 2 = q11EdgeS001G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH4 = N3.frac (13254669647075430527159015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53fa4729325dfd03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4834929853943377178769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4834929853943377178769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH5) = N3.frac (-4834929853943377178769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4834929853943377178769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254669647075430527159015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH5)) = N3.frac (13254669647075430527159015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254669647075430527159015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254669647075430527159015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH5)) = q11EdgeS001G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 4 1 q11EdgeS001G037082P00AtanH5 q11EdgeS001G037082P00AtanH4 q11EdgeS001G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd9ec397ee5d40d8 : q11EdgeS001G037082P00AtanH3 = N3.frac (16026673812210419335530496231184873785657100787431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanH3_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 3 3 = q11EdgeS001G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH3 = N3.frac (16026673812210419335530496231184873785657100787431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd9ec397ee5d40d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH4 = N3.frac (13254669647075430527159015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53fa4729325dfd03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4834929853943377178769 : Int) * (13254669647075430527159015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7120599775644680672862418384891347222593883615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH4) = N3.frac (-7120599775644680672862418384891347222593883615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7120599775644680672862418384891347222593883615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16026673812210419335530496231184873785657100787431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH4)) = N3.frac (16026673812210419335530496231184873785657100787431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16026673812210419335530496231184873785657100787431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16026673812210419335530496231184873785657100787431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH4)) = q11EdgeS001G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 3 2 q11EdgeS001G037082P00AtanH4 q11EdgeS001G037082P00AtanH3 q11EdgeS001G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bc60a1c96b95b1d : q11EdgeS001G037082P00AtanH2 = N3.frac (135659784769565250024468813060621731003892017993179857327187069773755460557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanH2_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 2 4 = q11EdgeS001G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH2 = N3.frac (135659784769565250024468813060621731003892017993179857327187069773755460557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc60a1c96b95b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH3 = N3.frac (16026673812210419335530496231184873785657100787431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd9ec397ee5d40d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4834929853943377178769 : Int) * (16026673812210419335530496231184873785657100787431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-77487843674068670689018899316598942964848413248560489635321545155252439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH3) = N3.frac (-77487843674068670689018899316598942964848413248560489635321545155252439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-77487843674068670689018899316598942964848413248560489635321545155252439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135659784769565250024468813060621731003892017993179857327187069773755460557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH3)) = N3.frac (135659784769565250024468813060621731003892017993179857327187069773755460557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135659784769565250024468813060621731003892017993179857327187069773755460557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135659784769565250024468813060621731003892017993179857327187069773755460557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH3)) = q11EdgeS001G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 2 3 q11EdgeS001G037082P00AtanH3 q11EdgeS001G037082P00AtanH2 q11EdgeS001G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4e510090904f9296 : q11EdgeS001G037082P00AtanH1 = N3.frac (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanH1_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 1 5 = q11EdgeS001G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH1 = N3.frac (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e510090904f9296
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH2 = N3.frac (135659784769565250024468813060621731003892017993179857327187069773755460557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc60a1c96b95b1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4834929853943377178769 : Int) * (135659784769565250024468813060621731003892017993179857327187069773755460557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-655905543361904098203035465077019803054208565747183312682621751053243903014664689619370917314333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH2) = N3.frac (-655905543361904098203035465077019803054208565747183312682621751053243903014664689619370917314333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-655905543361904098203035465077019803054208565747183312682621751053243903014664689619370917314333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH2)) = N3.frac (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH2)) = q11EdgeS001G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 1 4 q11EdgeS001G037082P00AtanH2 q11EdgeS001G037082P00AtanH1 q11EdgeS001G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54a2245e6402cca8 : q11EdgeS001G037082P00AtanH0 = N3.frac (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanH0_exact : hsum (-q11EdgeS001G037082P00AtanDown ^ 2) 0 6 = q11EdgeS001G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge8 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (-4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P00AtanH0 = N3.frac (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54a2245e6402cca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P00AtanH1 = N3.frac (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e510090904f9296
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4834929853943377178769 : Int) * (820387292199464669427474250480046504712878615410069766491563153758394862716502617689982290718638761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1322171670283653470015580630897119430446620375585135680469700116362521976781080628887112859790616751457851180305409888403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH1) = N3.frac (-1322171670283653470015580630897119430446620375585135680469700116362521976781080628887112859790616751457851180305409888403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1322171670283653470015580630897119430446620375585135680469700116362521976781080628887112859790616751457851180305409888403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH1)) = N3.frac (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P00AtanDown ^ 2)) * q11EdgeS001G037082P00AtanH1)) = q11EdgeS001G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P00AtanDown ^ 2) 0 5 q11EdgeS001G037082P00AtanH1 q11EdgeS001G037082P00AtanH0 q11EdgeS001G037082P00AtanH1_exact hBridge33
theorem q11EdgeS001G037082P00AtanP0_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41917569a0a5f891 : q11EdgeS001G037082P00AtanP1 = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP1_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP1 = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41917569a0a5f891
  have hBridge2 : q11EdgeS001G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP0 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4834929853943377178769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4834929853943377178769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP0 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 0 q11EdgeS001G037082P00AtanP0 q11EdgeS001G037082P00AtanP1 q11EdgeS001G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b6d8e7eb1595680 : q11EdgeS001G037082P00AtanP2 = N3.frac (23376546692552926578428272283336157784355361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP2_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP2 = N3.frac (23376546692552926578428272283336157784355361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b6d8e7eb1595680
  have hBridge2 : q11EdgeS001G037082P00AtanP1 = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41917569a0a5f891
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4834929853943377178769 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23376546692552926578428272283336157784355361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP1 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (23376546692552926578428272283336157784355361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23376546692552926578428272283336157784355361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23376546692552926578428272283336157784355361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP1 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 1 q11EdgeS001G037082P00AtanP1 q11EdgeS001G037082P00AtanP2 q11EdgeS001G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_905b588dfb8704cb : q11EdgeS001G037082P00AtanP3 = N3.frac (113023963485925458164742377379686523426778693601345331345520530609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP3_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP3 = N3.frac (113023963485925458164742377379686523426778693601345331345520530609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_905b588dfb8704cb
  have hBridge2 : q11EdgeS001G037082P00AtanP2 = N3.frac (23376546692552926578428272283336157784355361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b6d8e7eb1595680
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23376546692552926578428272283336157784355361 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (113023963485925458164742377379686523426778693601345331345520530609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP2 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (113023963485925458164742377379686523426778693601345331345520530609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113023963485925458164742377379686523426778693601345331345520530609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (113023963485925458164742377379686523426778693601345331345520530609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP2 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 2 q11EdgeS001G037082P00AtanP2 q11EdgeS001G037082P00AtanP3 q11EdgeS001G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_805efee45bf6d737 : q11EdgeS001G037082P00AtanP4 = N3.frac (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP4_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP4 = N3.frac (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_805efee45bf6d737
  have hBridge2 : q11EdgeS001G037082P00AtanP3 = N3.frac (113023963485925458164742377379686523426778693601345331345520530609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_905b588dfb8704cb
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113023963485925458164742377379686523426778693601345331345520530609 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP3 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP3 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 3 q11EdgeS001G037082P00AtanP3 q11EdgeS001G037082P00AtanP4 q11EdgeS001G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_008128a27b15c7a9 : q11EdgeS001G037082P00AtanP5 = N3.frac (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP5_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP5 = N3.frac (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_008128a27b15c7a9
  have hBridge2 : q11EdgeS001G037082P00AtanP4 = N3.frac (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_805efee45bf6d737
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (546462935269107170820058341809726688296062760517448933599990502333501031388686329440321 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP4 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP4 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 4 q11EdgeS001G037082P00AtanP4 q11EdgeS001G037082P00AtanP5 q11EdgeS001G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52cbbe014f87ae4b : q11EdgeS001G037082P00AtanP6 = N3.frac (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanP6_exact : (q11EdgeS001G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P00AtanP6 = N3.frac (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52cbbe014f87ae4b
  have hBridge2 : q11EdgeS001G037082P00AtanP5 = N3.frac (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_008128a27b15c7a9
  have hBridge3 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69533659863 : Int) * (69533659863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4834929853943377178769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P00AtanDown ^ 2) = (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanDown) := pow_two q11EdgeS001G037082P00AtanDown
  have hBridge10 : (q11EdgeS001G037082P00AtanDown ^ 2) = N3.frac (4834929853943377178769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2642109959806133511030267558627259609665903784195108715293121897825296949524022894810011408535301131733744849 : Int) * (4834929853943377178769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P00AtanP5 * (q11EdgeS001G037082P00AtanDown ^ 2)) = N3.frac (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P00AtanP5 * (q11EdgeS001G037082P00AtanDown ^ 2)) = q11EdgeS001G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P00AtanDown ^ 2) 5 q11EdgeS001G037082P00AtanP5 q11EdgeS001G037082P00AtanP6 q11EdgeS001G037082P00AtanP5_exact hBridge19
def q11EdgeS001G037082P00AtanSeries : QI := ⟨((1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Rat) / (5005 * 2 ^ 520)), ((1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P00AtanShifted : QI := ⟨((1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Rat) / (5005 * 2 ^ 520)), ((1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P00AtanPositive : QI := ⟨((494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G037082P00AtanValue : QI := ⟨((1657667641229 : Rat) / 1099511627776), ((1657667641231 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2de48f2450a916c9 : q11EdgeS001G037082P00AtanSeries.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_318d85e38b0080a6 : q11EdgeS001G037082P00AtanSeries.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanSeries_exact : atser q11EdgeS001G037082P00AtanRatio = q11EdgeS001G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P00AtanRatio q11EdgeS001G037082P00AtanDown q11EdgeS001G037082P00AtanUp q11EdgeS001G037082P00AtanH0 q11EdgeS001G037082P00AtanP6 q11EdgeS001G037082P00AtanSeries
    q11EdgeS001G037082P00AtanDown_exact q11EdgeS001G037082P00AtanUp_exact q11EdgeS001G037082P00AtanH0_exact q11EdgeS001G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00AtanDown = N3.frac (69533659863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P00AtanUp = N3.frac (8691707483) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G037082P00AtanH0 = N3.frac (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54a2245e6402cca8
  have hBridge7 : q11EdgeS001G037082P00AtanP6 = N3.frac (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52cbbe014f87ae4b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69533659863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69533659863 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (69533659863 : Int) * (992844031393176153547513300590262452186490109863665916759334152151786812499702779303526348153062448351364870029202375061357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (69036079175902804680015450652711786480235703943073647158209612166081833768043289844687157128933562545461809984417760824708151393214091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) = N3.frac (69036079175902804680015450652711786480235703943073647158209612166081833768043289844687157128933562545461809984417760824708151393214091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69533659863 : Int) * (12774416322067811244863331623602247538379815039454965178737775380646013380684376147454037438295139461004904886113910230324905910881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) = N3.frac (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat)) = N3.frac (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((69036079175902804680015450652711786480235703943073647158209612166081833768043289844687157128933562545461809984417760824708151393214091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) - ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat))) = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((69036079175902804680015450652711786480235703943073647158209612166081833768043289844687157128933562545461809984417760824708151393214091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (888251919487018647921213507036530223136031097058313473644861472987135247619454145195419372660482077887664208525711385828327995584677644669303 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1084973481809213852530249982778453709822808955034653280257683635093257699390599544706612666885293065306684122049242153795585552410398557115334160272580640719863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) + ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat))) = N3.frac (1084973481809213852530249982778453709822808955034653280257683635093257699390599544706612666885293065306684122049242153795585552410398557115334160272580640719863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8691707483 : Int) * 1099511627776 - (69533659863 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082P00AtanUp - q11EdgeS001G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1084973481809213852530249982778453709822808955034653280257683635093257699390599544706612666885293065306684122049242153795585552410398557115334160272580640719863 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) + ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P00AtanUp - q11EdgeS001G037082P00AtanDown)) = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P00AtanSeries.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de48f2450a916c9
  have hBridge52 : q11EdgeS001G037082P00AtanSeries.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_318d85e38b0080a6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) - ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat))) = q11EdgeS001G037082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanH0) + ((q11EdgeS001G037082P00AtanDown * q11EdgeS001G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P00AtanUp - q11EdgeS001G037082P00AtanDown)) = q11EdgeS001G037082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a92e54c4a12cfef4 : q11EdgeS001G037082P00AtanShifted.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4a57bdaa64558c6 : q11EdgeS001G037082P00AtanShifted.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanShifted_exact : atanS q11EdgeS001G037082P00AtanReduced = q11EdgeS001G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P00AtanReduced q11EdgeS001G037082P00AtanRatio q11EdgeS001G037082P00AtanIndex q11EdgeS001G037082P00AtanSeries q11EdgeS001G037082P00AtanShifted
    q11EdgeS001G037082P00AtanIndex_exact q11EdgeS001G037082P00AtanRatio_exact q11EdgeS001G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00AtanSeries.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de48f2450a916c9
  have hBridge5 : q11EdgeS001G037082P00AtanSeries.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_318d85e38b0080a6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P00AtanSeries.lo) = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P00AtanSeries.hi) = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P00AtanShifted.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a92e54c4a12cfef4
  have hBridge17 : q11EdgeS001G037082P00AtanShifted.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4a57bdaa64558c6
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P00AtanSeries.lo) = q11EdgeS001G037082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P00AtanSeries.hi) = q11EdgeS001G037082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3d3a249b37e6c06 : q11EdgeS001G037082P00AtanPositive.lo = N3.frac (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56d37db7f7608945 : q11EdgeS001G037082P00AtanPositive.hi = N3.frac (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P00AtanPositive_exact : atanP q11EdgeS001G037082P00AtanMagnitude = q11EdgeS001G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P00AtanMagnitude q11EdgeS001G037082P00AtanReduced q11EdgeS001G037082P00AtanShifted q11EdgeS001G037082P00AtanPositive
    q11EdgeS001G037082P00AtanReduced_exact q11EdgeS001G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00AtanMagnitude = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (1 : Int) * 3549014806250000000 < (56119339241794449237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52570324435544449236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P00AtanShifted.lo = N3.frac (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a92e54c4a12cfef4
  have hBridge24 : q11EdgeS001G037082P00AtanShifted.hi = N3.frac (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4a57bdaa64558c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1084973481824838204024581523896518603957923752394925013961721815703307779973524530259405593813995197352516899364897087585848192557990274233608998140538623050743 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P00AtanShifted.hi) = N3.frac (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1084973481809213168576271977774094810488408536906381465513738900191882992847265344612471999905601264833767173478042180294144987612631469302777560070794245356553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P00AtanShifted.lo) = N3.frac (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P00AtanPositive.lo = N3.frac (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d3a249b37e6c06
  have hBridge46 : q11EdgeS001G037082P00AtanPositive.hi = N3.frac (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56d37db7f7608945
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P00AtanShifted.hi) = q11EdgeS001G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P00AtanShifted.lo) = q11EdgeS001G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P00AtanValue_exact : atanI q11EdgeS001G037082P00AtanArgument = q11EdgeS001G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P00AtanArgument q11EdgeS001G037082P00AtanMagnitude q11EdgeS001G037082P00AtanPositive q11EdgeS001G037082P00AtanValue
    q11EdgeS001G037082P00AtanMagnitude_exact q11EdgeS001G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00AtanArgument = N3.frac (56119339241794449237) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (0 : Int) * 3549014806250000000 ≤ (56119339241794449237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56119339241794449237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P00AtanPositive.lo = N3.frac (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d3a249b37e6c06
  have hBridge10 : q11EdgeS001G037082P00AtanPositive.hi = N3.frac (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56d37db7f7608945
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1657667641229 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293816328258923958320516763542206694030201211243804224443144542012156676921092127960958104061152523326867801029361245806646266722267899253699981738849499128901416527748661248 rfl
  have hInt13 : (494002950427157924338896267793988573473000114549977012418072798132156567109218293144485824495586001117605176079413465446833231958340810031114178688892012340217805294313531173 : Int) * 1099511627776 < ((1657667641229 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33850071591479842867803525110235981106684657565106560984132923934266316099015794982857232180670482803935956051807517301376380657975228590938203872847038471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P00AtanPositive.lo) = N3.frac (1657667641229) 1099511627776 := root129_rdn_cert (1657667641229 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1657667641231 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293830673614817853164625339788911369293083275874162837490109647673363252153144775639768034790683659342757368517120411891976470532387481246087325423891439807319828135344603135 rfl
  have hInt17 : (494002950427455948240534400401349566811169713114831624407648503177941858705846623559829923597428063187897329502544098942371116194517199900175094196105430007604715399618107611 : Int) * 1099511627776 ≤ (1657667641231 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33835726235585948023694948863531305843802592934747947937167818273059740866963147304047301451139346788046388564048351216046176847855646598550860187805097792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G037082P00AtanPositive.hi) = N3.frac (1657667641231) 1099511627776 := root129_rup_cert (1657667641231 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P00AtanValue.lo = N3.frac (1657667641229) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082P00AtanValue.hi = N3.frac (1657667641231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657667641229 : Int) * 1099511627776 = (1657667641229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P00AtanPositive.lo) = q11EdgeS001G037082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657667641231 : Int) * 1099511627776 = (1657667641231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P00AtanPositive.hi) = q11EdgeS001G037082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P00 : EV := ⟨⟨((-326802643639 : Rat) / 1099511627776), ((-81700660909 : Rat) / 274877906944)⟩, ⟨((1684986063681 : Rat) / 2199023255552), ((1684986063683 : Rat) / 2199023255552)⟩, ⟨((1657667641229 : Rat) / 1099511627776), ((1657667641231 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082P00AtU_exact : edge q11EdgeS001G037082P00U q11EdgeS001G037082Y = q11EdgeS001G037082P00 := by
  refine q11Edge082_exact q11EdgeS001G037082P00U q11EdgeS001G037082Y q11EdgeS001G037082P00LogArgument q11EdgeS001G037082P00AtanArgument q11EdgeS001G037082P00LogValue q11EdgeS001G037082P00AtanValue q11EdgeS001G037082P00
    q11EdgeS001G037082P00LogArgument_exact q11EdgeS001G037082P00AtanArgument_exact q11EdgeS001G037082P00LogValue_exact q11EdgeS001G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P00U = N3.frac (168358017725383347711) (78401692340371445000) := rfl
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
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (168358017725383347711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168358017725383347711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P00LogValue.lo = N3.frac (1684986063681) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082P00LogValue.hi = N3.frac (1684986063683) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684986063681 : Int) * (2199023255552 : Int) = (1684986063681 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) = N3.frac (1684986063681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1684986063683 : Int) * (2199023255552 : Int) = (1684986063683 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) = N3.frac (1684986063683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P00AtanValue.lo = N3.frac (1657667641229) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082P00AtanValue.hi = N3.frac (1657667641231) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684986063681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514037191871 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-514037191871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168358017725383347711 : Int) * (-514037191871 : Int) * (172407144731109917064838512640000 : Int) = (-86542282660524098894347615657281 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (-86542282660524098894347615657281) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1657667641229 : Int) * (1077544654569436981655240704 : Int) = (220615762596121273008046875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.lo) = N3.frac (220615762596121273008046875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86542282660524098894347615657281 : Int) * 1077544654569436981655240704 + (220615762596121273008046875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-51243760645144695213060115657281 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.lo)) = N3.frac (-51243760645144695213060115657281) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1684986063683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514037191869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-514037191869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168358017725383347711 : Int) * (-514037191869 : Int) * (172407144731109917064838512640000 : Int) = (-86542282660187382858896848961859 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86542282660187382858896848961859) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1657667641231 : Int) * (1077544654569436981655240704 : Int) = (220615762596387449118515625 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.hi) = N3.frac (220615762596387449118515625) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86542282660187382858896848961859 : Int) * 1077544654569436981655240704 + (220615762596387449118515625 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-51243760644765390999934348961859 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.hi)) = N3.frac (-51243760644765390999934348961859) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-326802643639 : Int) * 172407144731109917064838512640000 ≤ (-51243760645144695213060115657281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71638958716142402892860640722944 rfl
  have hInt80 : (-51243760645144695213060115657281 : Int) * 1099511627776 < ((-326802643639 : Int)+1) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100768186014967514171977871917055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.lo))) = N3.frac (-326802643639) 1099511627776 := root129_rdn_cert (-326802643639 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-326802643636 : Int)-1) * 172407144731109917064838512640000 < (-51243760644765390999934348961859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143874062050129133054635242684415 rfl
  have hInt84 : (-51243760644765390999934348961859 : Int) * 1099511627776 ≤ (-326802643636 : Int) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28533082680980784010203269955584 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.hi))) = N3.frac (-326802643636) 1099511627776 := root129_rup_cert (-326802643636 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P00.g.lo = N3.frac (-326802643639) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-326802643639 : Int) * 1099511627776 = (-326802643639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.lo))) = q11EdgeS001G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P00.g.hi = N3.frac (-81700660909) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-326802643636 : Int) * 274877906944 = (-81700660909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P00AtanValue.hi))) = q11EdgeS001G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P00.l.lo = N3.frac (1684986063681) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684986063681 : Int) * 2199023255552 = (1684986063681 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.lo) = q11EdgeS001G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P00.l.hi = N3.frac (1684986063683) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1684986063683 : Int) * 2199023255552 = (1684986063683 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P00LogValue.hi) = q11EdgeS001G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P00.a.lo = N3.frac (1657667641229) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657667641229 : Int) * 1099511627776 = (1657667641229 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082P00AtanValue.lo = q11EdgeS001G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P00.a.hi = N3.frac (1657667641231) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657667641231 : Int) * 1099511627776 = (1657667641231 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082P00AtanValue.hi = q11EdgeS001G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P00_exact : edge (q11EdgeS001G037082X - pinnedEdge 0) q11EdgeS001G037082Y = q11EdgeS001G037082P00 := by
  rw [q11EdgeS001G037082P00U_exact]
  exact q11EdgeS001G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
