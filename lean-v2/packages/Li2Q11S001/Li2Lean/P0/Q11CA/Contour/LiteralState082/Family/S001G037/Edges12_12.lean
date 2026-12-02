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
def q11EdgeS001G037082F03U : Rat := ((462364364001776266461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082F03LogArgument : Rat := ((213894164653621896150424309230540473464521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082F03AtanArgument : Rat := ((154121454667258755487 : Rat) / 3549014806250000000)
theorem q11EdgeS001G037082F03U_exact : q11EdgeS001G037082X + frequencyEdge 3 = q11EdgeS001G037082F03U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 2 + (7 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (462364364001776266461 : Int) * 78401692340371445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G037082X + frequencyEdge 3) = N3.frac (462364364001776266461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082F03U = N3.frac (462364364001776266461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462364364001776266461 : Int) * 78401692340371445000 = (462364364001776266461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X + frequencyEdge 3) = q11EdgeS001G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082F03LogArgument_exact : q11EdgeS001G037082F03U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082F03LogArgument := by
  have hBridge1 : q11EdgeS001G037082F03U = N3.frac (462364364001776266461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462364364001776266461 : Int) * (462364364001776266461 : Int) * (6146825361834258508822600571388025000000 : Int) = (213780805098767060625072746730540473464521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082F03U * q11EdgeS001G037082F03U) = N3.frac (213780805098767060625072746730540473464521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03U ^ 2) = (q11EdgeS001G037082F03U * q11EdgeS001G037082F03U) := pow_two q11EdgeS001G037082F03U
  have hBridge8 : (q11EdgeS001G037082F03U ^ 2) = N3.frac (213780805098767060625072746730540473464521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((213780805098767060625072746730540473464521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082F03U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082F03LogArgument = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 = (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082F03U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082F03AtanArgument_exact : q11EdgeS001G037082F03U / q11EdgeS001G037082Y = q11EdgeS001G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G037082F03U = N3.frac (462364364001776266461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462364364001776266461 : Int) * 15680338468074289 * (3549014806250000000 : Int) = (154121454667258755487 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082F03U / q11EdgeS001G037082Y) = N3.frac (154121454667258755487) (3549014806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082F03AtanArgument = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hInt10 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (154121454667258755487 : Int) * 3549014806250000000 = (154121454667258755487 : Int) * 3549014806250000000 := rfl
  have hBridge13 : (q11EdgeS001G037082F03U / q11EdgeS001G037082Y) = q11EdgeS001G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082F03LogK : Int := 5
def q11EdgeS001G037082F03LogDown : Rat := ((298908261717 : Rat) / 274877906944)
def q11EdgeS001G037082F03LogUp : Rat := ((1195633046869 : Rat) / 1099511627776)
def q11EdgeS001G037082F03LogY : Rat := ((24030354773 : Rat) / 573786168661)
theorem q11EdgeS001G037082F03LogK_exact : logRed q11EdgeS001G037082F03LogArgument = q11EdgeS001G037082F03LogK := by
  have hBridge1 : q11EdgeS001G037082F03LogArgument = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2245680768806253713826938260440527082119 : Int) * 213894164653621896150424309230540473464521 + (78144079886333486933647672607164475888920 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082F03LogArgument.num = (213894164653621896150424309230540473464521 : Int) ∧ q11EdgeS001G037082F03LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-2245680768806253713826938260440527082119) (78144079886333486933647672607164475888920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 213894164653621896150424309230540473464521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213894164653621896150424309230540473464521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213894164653621896150424309230540473464521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213894164653621896150424309230540473464521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082F03LogArgument / pow2z (5 : Int)) = N3.frac (213894164653621896150424309230540473464521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196698411578696272282323218284416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196698411578696272282323218284416799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213894164653621896150424309230540473464521 : Int) * 3 ≤ (4 : Int) * 196698411578696272282323218284416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145111152353919400678019945446045779606437 rfl
  have hBridge42 : (q11EdgeS001G037082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196698411578696272282323218284416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196698411578696272282323218284416799999999 rfl
  have hInt45 : (2 : Int) * 196698411578696272282323218284416800000000 ≤ (213894164653621896150424309230540473464521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248285670803473143886626491122787820393563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213894164653621896150424309230540473464521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G037082F03LogDown_exact : rdn (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK) = q11EdgeS001G037082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogArgument = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213894164653621896150424309230540473464521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK) = N3.frac (213894164653621896150424309230540473464521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196698411578696272282323218284416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195633046868 : Int) * 196698411578696272282323218284416800000000 ≤ (213894164653621896150424309230540473464521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159060262320814620175231642778636494135296 rfl
  have hInt18 : (213894164653621896150424309230540473464521 : Int) * 1099511627776 < ((1195633046868 : Int)+1) * 196698411578696272282323218284416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37638149257881652107091575505780305864703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK)) = N3.frac (1195633046868) 1099511627776 := root129_rdn_cert (1195633046868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F03LogDown = N3.frac (298908261717) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195633046868 : Int) * 274877906944 = (298908261717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK)) = q11EdgeS001G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F03LogUp_exact : rup (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK) = q11EdgeS001G037082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogArgument = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213894164653621896150424309230540473464521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (213894164653621896150424309230540473464521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK) = N3.frac (213894164653621896150424309230540473464521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196698411578696272282323218284416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195633046869 : Int)-1) * 196698411578696272282323218284416800000000 < (213894164653621896150424309230540473464521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159060262320814620175231642778636494135295 rfl
  have hInt18 : (213894164653621896150424309230540473464521 : Int) * 1099511627776 ≤ (1195633046869 : Int) * 196698411578696272282323218284416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37638149257881652107091575505780305864704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK)) = N3.frac (1195633046869) 1099511627776 := root129_rup_cert (1195633046869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F03LogUp = N3.frac (1195633046869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195633046869 : Int) * 1099511627776 = (1195633046869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082F03LogArgument / pow2z q11EdgeS001G037082F03LogK)) = q11EdgeS001G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F03LogY_exact : logCoordinate q11EdgeS001G037082F03LogDown = q11EdgeS001G037082F03LogY := by
  have hBridge1 : q11EdgeS001G037082F03LogDown = N3.frac (298908261717) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((298908261717 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24030354773 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082F03LogDown - (1 : Rat)) = N3.frac (24030354773) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((298908261717 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (573786168661 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082F03LogDown + (1 : Rat)) = N3.frac (573786168661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24030354773 : Int) * 274877906944 * (573786168661 : Int) = (24030354773 : Int) * 274877906944 * (573786168661 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082F03LogDown - (1 : Rat)) / (q11EdgeS001G037082F03LogDown + (1 : Rat))) = N3.frac (24030354773) (573786168661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082F03LogDown = ((q11EdgeS001G037082F03LogDown - (1 : Rat)) / (q11EdgeS001G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082F03LogDown = N3.frac (24030354773) (573786168661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt23 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24030354773 : Int) * 573786168661 = (24030354773 : Int) * 573786168661 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082F03LogDown = q11EdgeS001G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082F03LogH0 : Rat := ((13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428 : Rat) / 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465)
def q11EdgeS001G037082F03LogH1 : Rat := ((13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947 : Rat) / 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665)
def q11EdgeS001G037082F03LogH2 : Rat := ((24761570416800946102813689071699183789710061532515170791853741899055294048 : Rat) / 123652724590305829739221524719130011608911693498841840018204129644435554865)
def q11EdgeS001G037082F03LogH3 : Rat := ((10745543883167094176278015726316764350998537583935 : Rat) / 75116187167459065263975773468756381817465549023013)
def q11EdgeS001G037082F03LogH4 : Rat := ((3626733362368011118795892 : Rat) / 32593826167320284314759179)
def q11EdgeS001G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F03LogP1 : Rat := ((577457950516243881529 : Rat) / 329230567346669538532921)
def q11EdgeS001G037082F03LogP2 : Rat := ((333457684614420767322066156316128187377841 : Rat) / 108392766475409906585823626939042398005000792241)
def q11EdgeS001G037082F03LogP3 : Rat := ((192557791141335446166248993041060930409187614322613662363798889 : Rat) / 35686212002974265437004769038709960060291975035740790770044481859865961)
def q11EdgeS001G037082F03LogP4 : Rat := ((111194027428410508522951004476552713100987145322758288372088971753191349751297821281 : Rat) / 11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081)
def q11EdgeS001G037082F03LogP5 : Rat := ((64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649 : Rat) / 3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601)
def q11EdgeS001G037082F03LogP6 : Rat := ((37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321 : Rat) / 1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521)
theorem q11EdgeS001G037082F03LogH6_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 6 0 = q11EdgeS001G037082F03LogH6 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082F03LogH5_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 5 1 = q11EdgeS001G037082F03LogH5 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329230567346669538532921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH6)) = q11EdgeS001G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 5 0 q11EdgeS001G037082F03LogH6 q11EdgeS001G037082F03LogH5 q11EdgeS001G037082F03LogH6_exact hBridge32
theorem q11EdgeS001G037082F03LogH4_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 4 2 = q11EdgeS001G037082F03LogH4 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH4 = N3.frac (3626733362368011118795892) (32593826167320284314759179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3621536240813364923862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (1 : Int) * (3621536240813364923862131 : Int) = (577457950516243881529 : Int) * 329230567346669538532921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH5) = N3.frac (577457950516243881529) (3621536240813364923862131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3621536240813364923862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32593826167320284314759179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3621536240813364923862131 + (577457950516243881529 : Int) * 9) * (32593826167320284314759179 : Int) = (3626733362368011118795892 : Int) * 9 * 3621536240813364923862131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH5)) = N3.frac (3626733362368011118795892) (32593826167320284314759179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32593826167320284314759179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32593826167320284314759179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3626733362368011118795892 : Int) * 32593826167320284314759179 = (3626733362368011118795892 : Int) * 32593826167320284314759179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH5)) = q11EdgeS001G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 4 1 q11EdgeS001G037082F03LogH5 q11EdgeS001G037082F03LogH4 q11EdgeS001G037082F03LogH5_exact hBridge32
theorem q11EdgeS001G037082F03LogH3_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 3 3 = q11EdgeS001G037082F03LogH3 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH3 = N3.frac (10745543883167094176278015726316764350998537583935) (75116187167459065263975773468756381817465549023013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH4 = N3.frac (3626733362368011118795892) (32593826167320284314759179) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32593826167320284314759179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10730883881065580751996539066965197402495078431859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (3626733362368011118795892 : Int) * (10730883881065580751996539066965197402495078431859 : Int) = (2094286014501917754496665621652421214779878868 : Int) * 329230567346669538532921 * 32593826167320284314759179 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH4) = N3.frac (2094286014501917754496665621652421214779878868) (10730883881065580751996539066965197402495078431859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10730883881065580751996539066965197402495078431859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75116187167459065263975773468756381817465549023013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10730883881065580751996539066965197402495078431859 + (2094286014501917754496665621652421214779878868 : Int) * 7) * (75116187167459065263975773468756381817465549023013 : Int) = (10745543883167094176278015726316764350998537583935 : Int) * 7 * 10730883881065580751996539066965197402495078431859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH4)) = N3.frac (10745543883167094176278015726316764350998537583935) (75116187167459065263975773468756381817465549023013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75116187167459065263975773468756381817465549023013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75116187167459065263975773468756381817465549023013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10745543883167094176278015726316764350998537583935 : Int) * 75116187167459065263975773468756381817465549023013 = (10745543883167094176278015726316764350998537583935 : Int) * 75116187167459065263975773468756381817465549023013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH4)) = q11EdgeS001G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 3 2 q11EdgeS001G037082F03LogH4 q11EdgeS001G037082F03LogH3 q11EdgeS001G037082F03LogH4_exact hBridge32
theorem q11EdgeS001G037082F03LogH2_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 2 4 = q11EdgeS001G037082F03LogH2 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH2 = N3.frac (24761570416800946102813689071699183789710061532515170791853741899055294048) (123652724590305829739221524719130011608911693498841840018204129644435554865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH3 = N3.frac (10745543883167094176278015726316764350998537583935) (75116187167459065263975773468756381817465549023013) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75116187167459065263975773468756381817465549023013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24730544918061165947844304943826002321782338699768368003640825928887110973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (10745543883167094176278015726316764350998537583935 : Int) * (24730544918061165947844304943826002321782338699768368003640825928887110973 : Int) = (6205099747956030993876825574636293585544566549360557642583194033636615 : Int) * 329230567346669538532921 * 75116187167459065263975773468756381817465549023013 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH3) = N3.frac (6205099747956030993876825574636293585544566549360557642583194033636615) (24730544918061165947844304943826002321782338699768368003640825928887110973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24730544918061165947844304943826002321782338699768368003640825928887110973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123652724590305829739221524719130011608911693498841840018204129644435554865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24730544918061165947844304943826002321782338699768368003640825928887110973 + (6205099747956030993876825574636293585544566549360557642583194033636615 : Int) * 5) * (123652724590305829739221524719130011608911693498841840018204129644435554865 : Int) = (24761570416800946102813689071699183789710061532515170791853741899055294048 : Int) * 5 * 24730544918061165947844304943826002321782338699768368003640825928887110973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH3)) = N3.frac (24761570416800946102813689071699183789710061532515170791853741899055294048) (123652724590305829739221524719130011608911693498841840018204129644435554865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123652724590305829739221524719130011608911693498841840018204129644435554865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123652724590305829739221524719130011608911693498841840018204129644435554865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24761570416800946102813689071699183789710061532515170791853741899055294048 : Int) * 123652724590305829739221524719130011608911693498841840018204129644435554865 = (24761570416800946102813689071699183789710061532515170791853741899055294048 : Int) * 123652724590305829739221524719130011608911693498841840018204129644435554865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH3)) = q11EdgeS001G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 2 3 q11EdgeS001G037082F03LogH3 q11EdgeS001G037082F03LogH2 q11EdgeS001G037082F03LogH3_exact hBridge32
theorem q11EdgeS001G037082F03LogH1_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 1 5 = q11EdgeS001G037082F03LogH1 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH1 = N3.frac (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947) (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH2 = N3.frac (24761570416800946102813689071699183789710061532515170791853741899055294048) (123652724590305829739221524719130011608911693498841840018204129644435554865) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123652724590305829739221524719130011608911693498841840018204129644435554865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (24761570416800946102813689071699183789710061532515170791853741899055294048 : Int) * (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) = (14298765704449529119314260894356878042568918650001147124414800508522521288836526297535970839392 : Int) * 329230567346669538532921 * 123652724590305829739221524719130011608911693498841840018204129644435554865 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH2) = N3.frac (14298765704449529119314260894356878042568918650001147124414800508522521288836526297535970839392) (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 + (14298765704449529119314260894356878042568918650001147124414800508522521288836526297535970839392 : Int) * 3) * (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) = (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947 : Int) * 3 * 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH2)) = N3.frac (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947) (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947 : Int) * 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 = (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947 : Int) * 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH2)) = q11EdgeS001G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 1 4 q11EdgeS001G037082F03LogH2 q11EdgeS001G037082F03LogH1 q11EdgeS001G037082F03LogH2_exact hBridge32
theorem q11EdgeS001G037082F03LogH0_exact : hsum (q11EdgeS001G037082F03LogY ^ 2) 0 6 = q11EdgeS001G037082F03LogH0 := by
  have hBridge1 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt2 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge6 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge8 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F03LogH0 = N3.frac (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428) (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F03LogH1 = N3.frac (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947) (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665) := rfl
  have hInt19 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (577457950516243881529 : Int) * (13584384322647070862622334140119906549112780306914484886187937717127207708300003027986016872242947 : Int) * (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) = (7844410729980771404739644058851126090143753557225938644506635423979224019728566663920800284880778642241433059573825963 : Int) * 329230567346669538532921 * 40710256670827864000509059637676649013210634164793451217190568749856055561033499505065442704210665 := rfl
  have hBridge23 : ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH1) = N3.frac (7844410729980771404739644058851126090143753557225938644506635423979224019728566663920800284880778642241433059573825963) (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 + (7844410729980771404739644058851126090143753557225938644506635423979224019728566663920800284880778642241433059573825963 : Int) * 1) * (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) = (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428 : Int) * 1 * 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH1)) = N3.frac (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428) (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428 : Int) * 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 = (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428 : Int) * 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F03LogY ^ 2) * q11EdgeS001G037082F03LogH1)) = q11EdgeS001G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 0 5 q11EdgeS001G037082F03LogH1 q11EdgeS001G037082F03LogH0 q11EdgeS001G037082F03LogH1_exact hBridge32
theorem q11EdgeS001G037082F03LogP0_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F03LogP0 := by
  have hBridge1 : q11EdgeS001G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082F03LogP1_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F03LogP1 := by
  have hBridge1 : q11EdgeS001G037082F03LogP1 = N3.frac (577457950516243881529) (329230567346669538532921) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (577457950516243881529 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 1 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP0 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577457950516243881529 : Int) * 329230567346669538532921 = (577457950516243881529 : Int) * 329230567346669538532921 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP0 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 0 q11EdgeS001G037082F03LogP0 q11EdgeS001G037082F03LogP1 q11EdgeS001G037082F03LogP0_exact hBridge19
theorem q11EdgeS001G037082F03LogP2_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F03LogP2 := by
  have hBridge1 : q11EdgeS001G037082F03LogP2 = N3.frac (333457684614420767322066156316128187377841) (108392766475409906585823626939042398005000792241) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP1 = N3.frac (577457950516243881529) (329230567346669538532921) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108392766475409906585823626939042398005000792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577457950516243881529 : Int) * (577457950516243881529 : Int) * (108392766475409906585823626939042398005000792241 : Int) = (333457684614420767322066156316128187377841 : Int) * 329230567346669538532921 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP1 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (333457684614420767322066156316128187377841) (108392766475409906585823626939042398005000792241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108392766475409906585823626939042398005000792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108392766475409906585823626939042398005000792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333457684614420767322066156316128187377841 : Int) * 108392766475409906585823626939042398005000792241 = (333457684614420767322066156316128187377841 : Int) * 108392766475409906585823626939042398005000792241 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP1 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 1 q11EdgeS001G037082F03LogP1 q11EdgeS001G037082F03LogP2 q11EdgeS001G037082F03LogP1_exact hBridge19
theorem q11EdgeS001G037082F03LogP3_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F03LogP3 := by
  have hBridge1 : q11EdgeS001G037082F03LogP3 = N3.frac (192557791141335446166248993041060930409187614322613662363798889) (35686212002974265437004769038709960060291975035740790770044481859865961) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP2 = N3.frac (333457684614420767322066156316128187377841) (108392766475409906585823626939042398005000792241) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (108392766475409906585823626939042398005000792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35686212002974265437004769038709960060291975035740790770044481859865961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333457684614420767322066156316128187377841 : Int) * (577457950516243881529 : Int) * (35686212002974265437004769038709960060291975035740790770044481859865961 : Int) = (192557791141335446166248993041060930409187614322613662363798889 : Int) * 108392766475409906585823626939042398005000792241 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP2 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (192557791141335446166248993041060930409187614322613662363798889) (35686212002974265437004769038709960060291975035740790770044481859865961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35686212002974265437004769038709960060291975035740790770044481859865961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35686212002974265437004769038709960060291975035740790770044481859865961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192557791141335446166248993041060930409187614322613662363798889 : Int) * 35686212002974265437004769038709960060291975035740790770044481859865961 = (192557791141335446166248993041060930409187614322613662363798889 : Int) * 35686212002974265437004769038709960060291975035740790770044481859865961 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP2 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 2 q11EdgeS001G037082F03LogP2 q11EdgeS001G037082F03LogP3 q11EdgeS001G037082F03LogP2_exact hBridge19
theorem q11EdgeS001G037082F03LogP4_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F03LogP4 := by
  have hBridge1 : q11EdgeS001G037082F03LogP4 = N3.frac (111194027428410508522951004476552713100987145322758288372088971753191349751297821281) (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP3 = N3.frac (192557791141335446166248993041060930409187614322613662363798889) (35686212002974265437004769038709960060291975035740790770044481859865961) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (35686212002974265437004769038709960060291975035740790770044481859865961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192557791141335446166248993041060930409187614322613662363798889 : Int) * (577457950516243881529 : Int) * (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 : Int) = (111194027428410508522951004476552713100987145322758288372088971753191349751297821281 : Int) * 35686212002974265437004769038709960060291975035740790770044481859865961 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP3 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (111194027428410508522951004476552713100987145322758288372088971753191349751297821281) (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111194027428410508522951004476552713100987145322758288372088971753191349751297821281 : Int) * 11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 = (111194027428410508522951004476552713100987145322758288372088971753191349751297821281 : Int) * 11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP3 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 3 q11EdgeS001G037082F03LogP3 q11EdgeS001G037082F03LogP4 q11EdgeS001G037082F03LogP3_exact hBridge19
theorem q11EdgeS001G037082F03LogP5_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F03LogP5 := by
  have hBridge1 : q11EdgeS001G037082F03LogP5 = N3.frac (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649) (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP4 = N3.frac (111194027428410508522951004476552713100987145322758288372088971753191349751297821281) (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111194027428410508522951004476552713100987145322758288372088971753191349751297821281 : Int) * (577457950516243881529 : Int) * (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 : Int) = (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649 : Int) * 11748991824192745743292657904091384996597585617545007566288764429972887607801875759037645802081 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP4 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649) (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649 : Int) * 3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 = (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649 : Int) * 3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP4 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 4 q11EdgeS001G037082F03LogP4 q11EdgeS001G037082F03LogP5 q11EdgeS001G037082F03LogP4_exact hBridge19
theorem q11EdgeS001G037082F03LogP6_exact : (q11EdgeS001G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F03LogP6 := by
  have hBridge1 : q11EdgeS001G037082F03LogP6 = N3.frac (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321) (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521) := rfl
  have hBridge2 : q11EdgeS001G037082F03LogP5 = N3.frac (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649) (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601) := rfl
  have hBridge3 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hInt4 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge8 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge10 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge9.trans hBridge8
  have hInt11 : (3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64209875188456940332605546086171915906699207394861623611809271136069300189119392305069230013384379018649 : Int) * (577457950516243881529 : Int) * (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 : Int) = (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321 : Int) * 3868127244030359572271039070420392870909791473152289550790094391108938898507594108119702203520660836124160947068808601 * 329230567346669538532921 := rfl
  have hBridge15 : (q11EdgeS001G037082F03LogP5 * (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321) (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321 : Int) * 1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 = (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321 : Int) * 1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 := rfl
  have hBridge19 : (q11EdgeS001G037082F03LogP5 * (q11EdgeS001G037082F03LogY ^ 2)) = q11EdgeS001G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03LogY ^ 2) 5 q11EdgeS001G037082F03LogP5 q11EdgeS001G037082F03LogP6 q11EdgeS001G037082F03LogP5_exact hBridge19
def q11EdgeS001G037082F03LogPositive : QI := ⟨((1951383323543 : Rat) / 549755813888), ((243922915443 : Rat) / 68719476736)⟩
theorem q11EdgeS001G037082F03LogPositive_exact : logPos q11EdgeS001G037082F03LogArgument q11EdgeS001G037082F03LogK = q11EdgeS001G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082F03LogArgument q11EdgeS001G037082F03LogK q11EdgeS001G037082F03LogDown q11EdgeS001G037082F03LogUp q11EdgeS001G037082F03LogY q11EdgeS001G037082F03LogH0 q11EdgeS001G037082F03LogP6 q11EdgeS001G037082F03LogPositive
    q11EdgeS001G037082F03LogDown_exact q11EdgeS001G037082F03LogUp_exact q11EdgeS001G037082F03LogY_exact q11EdgeS001G037082F03LogH0_exact q11EdgeS001G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03LogDown = N3.frac (298908261717) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082F03LogUp = N3.frac (1195633046869) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082F03LogY = N3.frac (24030354773) (573786168661) := rfl
  have hBridge7 : q11EdgeS001G037082F03LogH0 = N3.frac (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428) (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465) := rfl
  have hBridge8 : q11EdgeS001G037082F03LogP6 = N3.frac (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321) (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (298908261717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298908261716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (573786168661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573786168660 rfl
  have hInt15 : (0 : Int) * 573786168661 ≤ (24030354773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24030354773 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G037082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24030354773 : Int) * (13410905311295176689323890023065512423792571208029909232132183700616452507348542151298688935483970575812459114652995628428 : Int) * (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) = (322268812457533099968172678758699416564774612290823905243124385557021372552290857460052137809449521391466485238668967738342924286844 : Int) * 573786168661 * 13403060900565195917919150379006661297702427454472683293487677065192473283328813584634768135199089797170217681593421802465 := rfl
  have hBridge21 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0) = N3.frac (322268812457533099968172678758699416564774612290823905243124385557021372552290857460052137809449521391466485238668967738342924286844) (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (322268812457533099968172678758699416564774612290823905243124385557021372552290857460052137809449521391466485238668967738342924286844 : Int) * (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) = (644537624915066199936345357517398833129549224581647810486248771114042745104581714920104275618899042782932970477337935476685848573688 : Int) * 1 * 7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) = N3.frac (644537624915066199936345357517398833129549224581647810486248771114042745104581714920104275618899042782932970477337935476685848573688) (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (730719971932728382382431363771234212388798254177560311457758232061919621075966169348760784052464401923552072112042243175177384184288364124385782643305381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24030354773 : Int) * (37078502929230163627520358054934797296652999749326609944338122244432203598856295631296741027582049875304919755992667637634321 : Int) * (730719971932728382382431363771234212388798254177560311457758232061919621075966169348760784052464401923552072112042243175177384184288364124385782643305381 : Int) = (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 573786168661 * 1273505727121224533867295920742640852189229927341990804986958678246736569562745710642132226021201334577200874519011523327817074991952886453521 := rfl
  have hBridge31 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) = N3.frac (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133) (730719971932728382382431363771234212388798254177560311457758232061919621075966169348760784052464401923552072112042243175177384184288364124385782643305381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (573786168661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24030354773 : Int) * (24030354773 : Int) * (329230567346669538532921 : Int) = (577457950516243881529 : Int) * 573786168661 * 573786168661 := rfl
  have hBridge36 : (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) = N3.frac (577457950516243881529) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G037082F03LogY ^ 2) = (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogY) := pow_two q11EdgeS001G037082F03LogY
  have hBridge38 : (q11EdgeS001G037082F03LogY ^ 2) = N3.frac (577457950516243881529) (329230567346669538532921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329230567346669538532921 - (577457950516243881529 : Int) * 1) * (329230567346669538532921 : Int) = (328653109396153294651392 : Int) * 1 * 329230567346669538532921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2)) = N3.frac (328653109396153294651392) (329230567346669538532921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (730719971932728382382431363771234212388798254177560311457758232061919621075966169348760784052464401923552072112042243175177384184288364124385782643305381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329230567346669538532921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (729438316766884532350981316958446415307649095641068484451140670547788529698573623286147354382866036159176000787340840362293161875028357961637889480589312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328653109396153294651392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 329230567346669538532921 * (729438316766884532350981316958446415307649095641068484451140670547788529698573623286147354382866036159176000787340840362293161875028357961637889480589312 : Int) = (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 730719971932728382382431363771234212388798254177560311457758232061919621075966169348760784052464401923552072112042243175177384184288364124385782643305381 * (328653109396153294651392 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))) = N3.frac (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133) (729438316766884532350981316958446415307649095641068484451140670547788529698573623286147354382866036159176000787340840362293161875028357961637889480589312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (729438316766884532350981316958446415307649095641068484451140670547788529698573623286147354382866036159176000787340840362293161875028357961637889480589312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * (364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 : Int) = (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 1 * 729438316766884532350981316958446415307649095641068484451140670547788529698573623286147354382866036159176000787340840362293161875028357961637889480589312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2)))) = N3.frac (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133) (364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G037082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G037082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G037082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1195633046869 : Int) * 274877906944 - (298908261717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195633046868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (298908261717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1195633046868 : Int) = (1 : Int) * 1099511627776 * (298908261717 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) / q11EdgeS001G037082F03LogDown) = N3.frac (1) (1195633046868) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((644537624915066199936345357517398833129549224581647810486248771114042745104581714920104275618899042782932970477337935476685848573688 : Int) * 364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 - (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365) * (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) = (35304882425191344168680952241394147629821110558433945540340979741557304390006395365711199304392463574165261224421743923354041909013617212134211418433722001 : Int) * 7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 * 364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) = N3.frac (35304882425191344168680952241394147629821110558433945540340979741557304390006395365711199304392463574165261224421743923354041909013617212134211418433722001) (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((35304882425191344168680952241394147629821110558433945540340979741557304390006395365711199304392463574165261224421743923354041909013617212134211418433722001 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) * (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Int) = (28519598154622810762155626499163573117682385700385072655717499918449938088089198410029973365048609778163212321945478566604313614259286151268077752620460491679183408759181 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogK : Rat) * L2.lo)) = N3.frac (28519598154622810762155626499163573117682385700385072655717499918449938088089198410029973365048609778163212321945478566604313614259286151268077752620460491679183408759181) (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((644537624915066199936345357517398833129549224581647810486248771114042745104581714920104275618899042782932970477337935476685848573688 : Int) * 364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 + (891009579841120543742154830340071402421412909450998504811834860202348876426684161064630688931501236870157633288800396119028540070964133 : Int) * 7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365) * (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) = (35304882425191346226913081674382603674198768643998885133804800573363850505344922433137103850032875633462152656189601093418174806142532247090138982360869231 : Int) * 7690490962465356055185666331530538233005986171181179955054357235453629967775843070994273067307973389172794803176847517577297115549365 * 364719158383442266175490658479223207653824547820534242225570335273894264849286811643073677191433018079588000393670420181146580937514178980818944740294656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) = N3.frac (35304882425191346226913081674382603674198768643998885133804800573363850505344922433137103850032875633462152656189601093418174806142532247090138982360869231) (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195633046868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((35304882425191346226913081674382603674198768643998885133804800573363850505344922433137103850032875633462152656189601093418174806142532247090138982360869231 : Int) * 1195633046868 + (1 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) * (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) = (35304882425543670570102119197476129093952282834249960743164282446405442123783048432455320168419527463087553749165979057925516854061180527232641977012250991 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 * 1195633046868 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) / q11EdgeS001G037082F03LogDown)) = N3.frac (35304882425543670570102119197476129093952282834249960743164282446405442123783048432455320168419527463087553749165979057925516854061180527232641977012250991) (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((35304882425543670570102119197476129093952282834249960743164282446405442123783048432455320168419527463087553749165979057925516854061180527232641977012250991 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680) * (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Int) = (28519598154629530854996344198133344704125230679261826066572299941881939640339666125349623256778569175024499305636212682471567788440671382126776636888127754206920633450099 : Int) * 421250627932875817432691710543502804840167352732717049770533737241347875900926267447750097156105135881924140454689335309224300982828876722845881175040327680 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) / q11EdgeS001G037082F03LogDown)) + ((q11EdgeS001G037082F03LogK : Rat) * L2.hi)) = N3.frac (28519598154629530854996344198133344704125230679261826066572299941881939640339666125349623256778569175024499305636212682471567788440671382126776636888127754206920633450099) (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902766647086 : Int) * 8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 ≤ (28519598154622810762155626499163573117682385700385072655717499918449938088089198410029973365048609778163212321945478566604313614259286151268077752620460491679183408759181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097156574182895924443355080885853405726660508711618690901078371576353659731085829942629311847591247635854355712134333411548153710330168806734218386653339259477694611456 rfl
  have hInt114 : (28519598154622810762155626499163573117682385700385072655717499918449938088089198410029973365048609778163212321945478566604313614259286151268077752620460491679183408759181 : Int) * 1099511627776 < ((3902766647086 : Int)+1) * 8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6937561518408882209572523797583667255439861569472834315281282034180556204712240499245719404051020505483121101568774924653185370284666411752917751046946660740522305388543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogK : Rat) * L2.lo))) = N3.frac (3902766647086) 1099511627776 := root129_rdn_cert (3902766647086 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902766647088 : Int)-1) * 8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 < (28519598154629530854996344198133344704125230679261826066572299941881939640339666125349623256778569175024499305636212682471567788440671382126776636888127754206920633450099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451258699694478876774191431102709057767617285648447031401686730489917523731784115184097665289816210597110804052052065052322089688890078824951757171337609159386358349823 rfl
  have hInt118 : (28519598154629530854996344198133344704125230679261826066572299941881939640339666125349623256778569175024499305636212682471567788440671382126776636888127754206920633450099 : Int) * 1099511627776 ≤ (3902766647088 : Int) * 8034718092591778134015878878469520661166522078184453006182360405756909864443326329188348715898611753118975457280909258064733523994996580559651969433600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7583459392897299257241687447366811603398904792536005974780673675266992340711542214004251050608795542521864653228857193012411434306106501734700212262262390840613641650176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) / q11EdgeS001G037082F03LogDown)) + ((q11EdgeS001G037082F03LogK : Rat) * L2.hi))) = N3.frac (3902766647088) 1099511627776 := root129_rup_cert (3902766647088 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G037082F03LogPositive.lo = N3.frac (1951383323543) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G037082F03LogPositive.hi = N3.frac (243922915443) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902766647086 : Int) * 549755813888 = (1951383323543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogK : Rat) * L2.lo))) = q11EdgeS001G037082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902766647088 : Int) * 68719476736 = (243922915443 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F03LogY * q11EdgeS001G037082F03LogP6) / ((1 : Rat) - (q11EdgeS001G037082F03LogY ^ 2))))) + ((q11EdgeS001G037082F03LogUp - q11EdgeS001G037082F03LogDown) / q11EdgeS001G037082F03LogDown)) + ((q11EdgeS001G037082F03LogK : Rat) * L2.hi))) = q11EdgeS001G037082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G037082F03LogValue : QI := ⟨((1951383323543 : Rat) / 549755813888), ((243922915443 : Rat) / 68719476736)⟩
theorem q11EdgeS001G037082F03LogValue_exact : logI q11EdgeS001G037082F03LogArgument = q11EdgeS001G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082F03LogArgument q11EdgeS001G037082F03LogK q11EdgeS001G037082F03LogPositive q11EdgeS001G037082F03LogValue q11EdgeS001G037082F03LogK_exact q11EdgeS001G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03LogArgument = N3.frac (213894164653621896150424309230540473464521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (213894164653621896150424309230540473464521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213894164653621896150424309230540473464520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F03LogPositive.lo = N3.frac (1951383323543) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082F03LogPositive.hi = N3.frac (243922915443) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G037082F03LogValue.lo = N3.frac (1951383323543) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082F03LogValue.hi = N3.frac (243922915443) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951383323543 : Int) * 549755813888 = (1951383323543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082F03LogPositive.lo = q11EdgeS001G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (243922915443 : Int) * 68719476736 = (243922915443 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G037082F03LogPositive.hi = q11EdgeS001G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082F03AtanMagnitude : Rat := ((154121454667258755487 : Rat) / 3549014806250000000)
def q11EdgeS001G037082F03AtanReduced : Rat := ((3549014806250000000 : Rat) / 154121454667258755487)
def q11EdgeS001G037082F03AtanRatio : Rat := ((3549014806250000000 : Rat) / 154121454667258755487)
def q11EdgeS001G037082F03AtanDown : Rat := ((25318882793 : Rat) / 1099511627776)
def q11EdgeS001G037082F03AtanUp : Rat := ((12659441397 : Rat) / 549755813888)
def q11EdgeS001G037082F03AtanIndex : Nat := 0
theorem q11EdgeS001G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082F03AtanArgument = q11EdgeS001G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082F03AtanArgument = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (0 : Int) * 3549014806250000000 ≤ (154121454667258755487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154121454667258755487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082F03AtanMagnitude = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154121454667258755487 : Int) * 3549014806250000000 = (154121454667258755487 : Int) * 3549014806250000000 := rfl
  have hBridge11 : q11EdgeS001G037082F03AtanArgument = q11EdgeS001G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082F03AtanMagnitude = q11EdgeS001G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G037082F03AtanMagnitude = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (1 : Int) * 3549014806250000000 < (154121454667258755487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150572439861008755486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3549014806250000000 * (154121454667258755487 : Int) = (3549014806250000000 : Int) * 1 * (154121454667258755487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082F03AtanMagnitude) = N3.frac (3549014806250000000) (154121454667258755487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082F03AtanReduced = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hInt14 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3549014806250000000 : Int) * 154121454667258755487 = (3549014806250000000 : Int) * 154121454667258755487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082F03AtanMagnitude) = q11EdgeS001G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082F03AtanIndex_exact : atIdx q11EdgeS001G037082F03AtanReduced = q11EdgeS001G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G037082F03AtanReduced = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (154121454667258755487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154121454667258755486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3549014806250000000 : Int) * 8 < (1 : Int) * 154121454667258755487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125729336217258755486 rfl
  have hBridge13 : q11EdgeS001G037082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082F03AtanIndex]
theorem q11EdgeS001G037082F03AtanRatio_exact : (q11EdgeS001G037082F03AtanReduced - (q11EdgeS001G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082F03AtanReduced * ((q11EdgeS001G037082F03AtanIndex : Rat) / 4)) = q11EdgeS001G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G037082F03AtanReduced = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3549014806250000000 : Int) * 1 - (0 : Int) * 154121454667258755487) * (154121454667258755487 : Int) = (3549014806250000000 : Int) * 154121454667258755487 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082F03AtanReduced - ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3549014806250000000) (154121454667258755487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3549014806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 154121454667258755487 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082F03AtanReduced * ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082F03AtanReduced * ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3549014806250000000 : Int) * 1 * (154121454667258755487 : Int) = (3549014806250000000 : Int) * 154121454667258755487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F03AtanReduced - ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F03AtanReduced * ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3549014806250000000) (154121454667258755487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082F03AtanRatio = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hInt35 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (154121454667258755487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3549014806250000000 : Int) * 154121454667258755487 = (3549014806250000000 : Int) * 154121454667258755487 := rfl
  have hBridge38 : ((q11EdgeS001G037082F03AtanReduced - ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F03AtanReduced * ((q11EdgeS001G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082F03AtanDown_exact : rdn q11EdgeS001G037082F03AtanRatio = q11EdgeS001G037082F03AtanDown := by
  have hBridge1 : q11EdgeS001G037082F03AtanRatio = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hInt2 : 0 < (154121454667258755487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25318882793 : Int) * 154121454667258755487 ≤ (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14075513621601364809 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 < ((25318882793 : Int)+1) * 154121454667258755487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140045941045657390677 rfl
  have hBridge5 : (rdn q11EdgeS001G037082F03AtanRatio) = N3.frac (25318882793) 1099511627776 := root129_rdn_cert (25318882793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25318882793 : Int) * 1099511627776 = (25318882793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082F03AtanRatio) = q11EdgeS001G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082F03AtanUp_exact : rup q11EdgeS001G037082F03AtanRatio = q11EdgeS001G037082F03AtanUp := by
  have hBridge1 : q11EdgeS001G037082F03AtanRatio = N3.frac (3549014806250000000) (154121454667258755487) := rfl
  have hInt2 : 0 < (154121454667258755487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25318882794 : Int)-1) * 154121454667258755487 < (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14075513621601364808 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 ≤ (25318882794 : Int) * 154121454667258755487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140045941045657390678 rfl
  have hBridge5 : (rup q11EdgeS001G037082F03AtanRatio) = N3.frac (25318882794) 1099511627776 := root129_rup_cert (25318882794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F03AtanUp = N3.frac (12659441397) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25318882794 : Int) * 549755813888 = (12659441397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082F03AtanRatio) = q11EdgeS001G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082F03AtanH0 : Rat := ((8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G037082F03AtanH1 : Rat := ((2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G037082F03AtanH2 : Rat := ((1223961446760327097277084768051278481258679293343290353475692644360465196213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G037082F03AtanH3 : Rat := ((144629014767477553020856596210514384061659744881439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G037082F03AtanH4 : Rat := ((13292414603327949878440295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F03AtanP1 : Rat := ((641045825885671480849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082F03AtanP2 : Rat := ((410939750885442636024051782839260573760801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082F03AtanP3 : Rat := ((263431211995610672806642133377178692984772507804735014778400049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082F03AtanP4 : Rat := ((168871478857789651758138328943261504728207627180519091249809722264072895976764161601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082F03AtanP5 : Rat := ((108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082F03AtanP6 : Rat := ((69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082F03AtanH6_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 6 0 = q11EdgeS001G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082F03AtanH5_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 5 1 = q11EdgeS001G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-641045825885671480849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH6)) = q11EdgeS001G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 5 0 q11EdgeS001G037082F03AtanH6 q11EdgeS001G037082F03AtanH5 q11EdgeS001G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b98f914f14426eb0 : q11EdgeS001G037082F03AtanH4 = N3.frac (13292414603327949878440295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanH4_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 4 2 = q11EdgeS001G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH4 = N3.frac (13292414603327949878440295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b98f914f14426eb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-641045825885671480849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-641045825885671480849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH5) = N3.frac (-641045825885671480849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-641045825885671480849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292414603327949878440295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH5)) = N3.frac (13292414603327949878440295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292414603327949878440295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292414603327949878440295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH5)) = q11EdgeS001G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 4 1 q11EdgeS001G037082F03AtanH5 q11EdgeS001G037082F03AtanH4 q11EdgeS001G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4dcf96f7d7e95551 : q11EdgeS001G037082F03AtanH3 = N3.frac (144629014767477553020856596210514384061659744881439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanH3_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 3 3 = q11EdgeS001G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH3 = N3.frac (144629014767477553020856596210514384061659744881439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dcf96f7d7e95551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH4 = N3.frac (13292414603327949878440295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b98f914f14426eb0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-641045825885671480849 : Int) * (13292414603327949878440295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8521046897405125901171746913947840611082410455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH4) = N3.frac (-8521046897405125901171746913947840611082410455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8521046897405125901171746913947840611082410455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144629014767477553020856596210514384061659744881439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH4)) = N3.frac (144629014767477553020856596210514384061659744881439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144629014767477553020856596210514384061659744881439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144629014767477553020856596210514384061659744881439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH4)) = q11EdgeS001G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 3 2 q11EdgeS001G037082F03AtanH4 q11EdgeS001G037082F03AtanH3 q11EdgeS001G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a3e03e5d09889c0b : q11EdgeS001G037082F03AtanH2 = N3.frac (1223961446760327097277084768051278481258679293343290353475692644360465196213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanH2_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 2 4 = q11EdgeS001G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH2 = N3.frac (1223961446760327097277084768051278481258679293343290353475692644360465196213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3e03e5d09889c0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH3 = N3.frac (144629014767477553020856596210514384061659744881439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dcf96f7d7e95551
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-641045825885671480849 : Int) * (144629014767477553020856596210514384061659744881439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-92713826218648624828079992712810041953409438302716900516090627064061711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH3) = N3.frac (-92713826218648624828079992712810041953409438302716900516090627064061711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-92713826218648624828079992712810041953409438302716900516090627064061711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223961446760327097277084768051278481258679293343290353475692644360465196213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH3)) = N3.frac (1223961446760327097277084768051278481258679293343290353475692644360465196213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223961446760327097277084768051278481258679293343290353475692644360465196213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223961446760327097277084768051278481258679293343290353475692644360465196213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH3)) = q11EdgeS001G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 2 3 q11EdgeS001G037082F03AtanH3 q11EdgeS001G037082F03AtanH2 q11EdgeS001G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_17405a25f50ba85c : q11EdgeS001G037082F03AtanH1 = N3.frac (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanH1_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 1 5 = q11EdgeS001G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH1 = N3.frac (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17405a25f50ba85c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH2 = N3.frac (1223961446760327097277084768051278481258679293343290353475692644360465196213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3e03e5d09889c0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-641045825885671480849 : Int) * (1223961446760327097277084768051278481258679293343290353475692644360465196213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-784615376490695208398147432559382798516894602475728756027691844131479367546859379605493056824837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH2) = N3.frac (-784615376490695208398147432559382798516894602475728756027691844131479367546859379605493056824837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-784615376490695208398147432559382798516894602475728756027691844131479367546859379605493056824837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH2)) = N3.frac (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH2)) = q11EdgeS001G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 1 4 q11EdgeS001G037082F03AtanH2 q11EdgeS001G037082F03AtanH1 q11EdgeS001G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43c462f2194056ec : q11EdgeS001G037082F03AtanH0 = N3.frac (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanH0_exact : hsum (-q11EdgeS001G037082F03AtanDown ^ 2) 0 6 = q11EdgeS001G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge8 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (-641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F03AtanH0 = N3.frac (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43c462f2194056ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F03AtanH1 = N3.frac (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17405a25f50ba85c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-641045825885671480849 : Int) * (2466280411112160449957851923193273309567606828719458220532805365190532303909092975896915717354920443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1580998763007048287074190062077129395631895893712428328407451419453267208521146214373281538426297400553775993068393096107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH1) = N3.frac (-1580998763007048287074190062077129395631895893712428328407451419453267208521146214373281538426297400553775993068393096107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1580998763007048287074190062077129395631895893712428328407451419453267208521146214373281538426297400553775993068393096107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH1)) = N3.frac (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F03AtanDown ^ 2)) * q11EdgeS001G037082F03AtanH1)) = q11EdgeS001G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F03AtanDown ^ 2) 0 5 q11EdgeS001G037082F03AtanH1 q11EdgeS001G037082F03AtanH0 q11EdgeS001G037082F03AtanH1_exact hBridge33
theorem q11EdgeS001G037082F03AtanP0_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7bd31b471ff9522 : q11EdgeS001G037082F03AtanP1 = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP1_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP1 = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7bd31b471ff9522
  have hBridge2 : q11EdgeS001G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP0 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (641045825885671480849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (641045825885671480849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP0 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 0 q11EdgeS001G037082F03AtanP0 q11EdgeS001G037082F03AtanP1 q11EdgeS001G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f38802025d332ef : q11EdgeS001G037082F03AtanP2 = N3.frac (410939750885442636024051782839260573760801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP2_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP2 = N3.frac (410939750885442636024051782839260573760801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f38802025d332ef
  have hBridge2 : q11EdgeS001G037082F03AtanP1 = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7bd31b471ff9522
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (641045825885671480849 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (410939750885442636024051782839260573760801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP1 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (410939750885442636024051782839260573760801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410939750885442636024051782839260573760801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (410939750885442636024051782839260573760801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP1 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 1 q11EdgeS001G037082F03AtanP1 q11EdgeS001G037082F03AtanP2 q11EdgeS001G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b250f483fdda60a : q11EdgeS001G037082F03AtanP3 = N3.frac (263431211995610672806642133377178692984772507804735014778400049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP3_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP3 = N3.frac (263431211995610672806642133377178692984772507804735014778400049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b250f483fdda60a
  have hBridge2 : q11EdgeS001G037082F03AtanP2 = N3.frac (410939750885442636024051782839260573760801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f38802025d332ef
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410939750885442636024051782839260573760801 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (263431211995610672806642133377178692984772507804735014778400049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP2 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (263431211995610672806642133377178692984772507804735014778400049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263431211995610672806642133377178692984772507804735014778400049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (263431211995610672806642133377178692984772507804735014778400049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP2 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 2 q11EdgeS001G037082F03AtanP2 q11EdgeS001G037082F03AtanP3 q11EdgeS001G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f8a2045e86d8c30 : q11EdgeS001G037082F03AtanP4 = N3.frac (168871478857789651758138328943261504728207627180519091249809722264072895976764161601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP4_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP4 = N3.frac (168871478857789651758138328943261504728207627180519091249809722264072895976764161601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f8a2045e86d8c30
  have hBridge2 : q11EdgeS001G037082F03AtanP3 = N3.frac (263431211995610672806642133377178692984772507804735014778400049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b250f483fdda60a
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263431211995610672806642133377178692984772507804735014778400049 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (168871478857789651758138328943261504728207627180519091249809722264072895976764161601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP3 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (168871478857789651758138328943261504728207627180519091249809722264072895976764161601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168871478857789651758138328943261504728207627180519091249809722264072895976764161601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (168871478857789651758138328943261504728207627180519091249809722264072895976764161601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP3 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 3 q11EdgeS001G037082F03AtanP3 q11EdgeS001G037082F03AtanP4 q11EdgeS001G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fabf054a920b0446 : q11EdgeS001G037082F03AtanP5 = N3.frac (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP5_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP5 = N3.frac (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fabf054a920b0446
  have hBridge2 : q11EdgeS001G037082F03AtanP4 = N3.frac (168871478857789651758138328943261504728207627180519091249809722264072895976764161601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f8a2045e86d8c30
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168871478857789651758138328943261504728207627180519091249809722264072895976764161601 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP4 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP4 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 4 q11EdgeS001G037082F03AtanP4 q11EdgeS001G037082F03AtanP5 q11EdgeS001G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62209cc14bf0cdb0 : q11EdgeS001G037082F03AtanP6 = N3.frac (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanP6_exact : (q11EdgeS001G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G037082F03AtanP6 = N3.frac (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62209cc14bf0cdb0
  have hBridge2 : q11EdgeS001G037082F03AtanP5 = N3.frac (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fabf054a920b0446
  have hBridge3 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25318882793 : Int) * (25318882793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (641045825885671480849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F03AtanDown ^ 2) = (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanDown) := pow_two q11EdgeS001G037082F03AtanDown
  have hBridge10 : (q11EdgeS001G037082F03AtanDown ^ 2) = N3.frac (641045825885671480849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108254356632926477740897641493132839671799953329715949204991400693528212368662809613771015125389612679249 : Int) * (641045825885671480849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F03AtanP5 * (q11EdgeS001G037082F03AtanDown ^ 2)) = N3.frac (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F03AtanP5 * (q11EdgeS001G037082F03AtanDown ^ 2)) = q11EdgeS001G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F03AtanDown ^ 2) 5 q11EdgeS001G037082F03AtanP5 q11EdgeS001G037082F03AtanP6 q11EdgeS001G037082F03AtanP5_exact hBridge19
def q11EdgeS001G037082F03AtanSeries : QI := ⟨((3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Rat) / (45045 * 2 ^ 520)), ((3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G037082F03AtanShifted : QI := ⟨((3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Rat) / (45045 * 2 ^ 520)), ((3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G037082F03AtanPositive : QI := ⟨((4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G037082F03AtanValue : QI := ⟨((425448604291 : Rat) / 274877906944), ((850897208583 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e65d908e8ec44270 : q11EdgeS001G037082F03AtanSeries.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db67e59d5f469c8d : q11EdgeS001G037082F03AtanSeries.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanSeries_exact : atser q11EdgeS001G037082F03AtanRatio = q11EdgeS001G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082F03AtanRatio q11EdgeS001G037082F03AtanDown q11EdgeS001G037082F03AtanUp q11EdgeS001G037082F03AtanH0 q11EdgeS001G037082F03AtanP6 q11EdgeS001G037082F03AtanSeries
    q11EdgeS001G037082F03AtanDown_exact q11EdgeS001G037082F03AtanUp_exact q11EdgeS001G037082F03AtanH0_exact q11EdgeS001G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03AtanDown = N3.frac (25318882793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082F03AtanUp = N3.frac (12659441397) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082F03AtanH0 = N3.frac (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43c462f2194056ec
  have hBridge7 : q11EdgeS001G037082F03AtanP6 = N3.frac (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62209cc14bf0cdb0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25318882793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25318882793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25318882793 : Int) * (8945914828808131214870685740928359015156798676259547043629827218993890743079833593177347867577251288524850714892501671451733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (226500569026753734114675590926101484914579896201313023244933252636547463107085982587601315121776910247268921118185509414043021983730269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) = N3.frac (226500569026753734114675590926101484914579896201313023244933252636547463107085982587601315121776910247268921118185509414043021983730269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25318882793 : Int) * (69396003453476372435197623884842023313756199893604817484590419664406763173192512394791120264724391415697431265138008283202401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) = N3.frac (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat)) = N3.frac (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((226500569026753734114675590926101484914579896201313023244933252636547463107085982587601315121776910247268921118185509414043021983730269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) - ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat))) = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((226500569026753734114675590926101484914579896201313023244933252636547463107085982587601315121776910247268921118185509414043021983730269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1757029277741191502081584626932412517601966689683259444152501919093797230658569980948916117699723998702298602553202938691864741615185993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3559691018700025933590797344616395728935361500005396647709544166791738312502299262767637116396927299738700117881294643041177298248973749497304237296153281203217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) + ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat))) = N3.frac (3559691018700025933590797344616395728935361500005396647709544166791738312502299262767637116396927299738700117881294643041177298248973749497304237296153281203217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12659441397 : Int) * 1099511627776 - (25318882793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082F03AtanUp - q11EdgeS001G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3559691018700025933590797344616395728935361500005396647709544166791738312502299262767637116396927299738700117881294643041177298248973749497304237296153281203217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) + ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F03AtanUp - q11EdgeS001G037082F03AtanDown)) = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082F03AtanSeries.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65d908e8ec44270
  have hBridge52 : q11EdgeS001G037082F03AtanSeries.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db67e59d5f469c8d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) - ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat))) = q11EdgeS001G037082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanH0) + ((q11EdgeS001G037082F03AtanDown * q11EdgeS001G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F03AtanUp - q11EdgeS001G037082F03AtanDown)) = q11EdgeS001G037082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f568fb9e87a0de7 : q11EdgeS001G037082F03AtanShifted.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed18eae9b05af043 : q11EdgeS001G037082F03AtanShifted.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanShifted_exact : atanS q11EdgeS001G037082F03AtanReduced = q11EdgeS001G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082F03AtanReduced q11EdgeS001G037082F03AtanRatio q11EdgeS001G037082F03AtanIndex q11EdgeS001G037082F03AtanSeries q11EdgeS001G037082F03AtanShifted
    q11EdgeS001G037082F03AtanIndex_exact q11EdgeS001G037082F03AtanRatio_exact q11EdgeS001G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03AtanSeries.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65d908e8ec44270
  have hBridge5 : q11EdgeS001G037082F03AtanSeries.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db67e59d5f469c8d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082F03AtanSeries.lo) = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082F03AtanSeries.hi) = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082F03AtanShifted.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f568fb9e87a0de7
  have hBridge17 : q11EdgeS001G037082F03AtanShifted.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed18eae9b05af043
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082F03AtanSeries.lo) = q11EdgeS001G037082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082F03AtanSeries.hi) = q11EdgeS001G037082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54c2f8462ebe1fe5 : q11EdgeS001G037082F03AtanPositive.lo = N3.frac (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9ae2669928618c4 : q11EdgeS001G037082F03AtanPositive.hi = N3.frac (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F03AtanPositive_exact : atanP q11EdgeS001G037082F03AtanMagnitude = q11EdgeS001G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082F03AtanMagnitude q11EdgeS001G037082F03AtanReduced q11EdgeS001G037082F03AtanShifted q11EdgeS001G037082F03AtanPositive
    q11EdgeS001G037082F03AtanReduced_exact q11EdgeS001G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03AtanMagnitude = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (1 : Int) * 3549014806250000000 < (154121454667258755487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150572439861008755486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082F03AtanShifted.lo = N3.frac (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f568fb9e87a0de7
  have hBridge24 : q11EdgeS001G037082F03AtanShifted.hi = N3.frac (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed18eae9b05af043
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3559691018840645097039781214678979776151394676247842251045887792282189037748624132742773458755246488151195113722189047153541059577299203561777778107775122181137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F03AtanShifted.hi) = N3.frac (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3559691018700025933578621131721649271825936118540755028962562537632233324554322424468317101588463409770724129185635555730170368933280053132169614636760042271727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F03AtanShifted.lo) = N3.frac (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082F03AtanPositive.lo = N3.frac (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c2f8462ebe1fe5
  have hBridge46 : q11EdgeS001G037082F03AtanPositive.hi = N3.frac (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ae2669928618c4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F03AtanShifted.hi) = q11EdgeS001G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F03AtanShifted.lo) = q11EdgeS001G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082F03AtanValue_exact : atanI q11EdgeS001G037082F03AtanArgument = q11EdgeS001G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082F03AtanArgument q11EdgeS001G037082F03AtanMagnitude q11EdgeS001G037082F03AtanPositive q11EdgeS001G037082F03AtanValue
    q11EdgeS001G037082F03AtanMagnitude_exact q11EdgeS001G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03AtanArgument = N3.frac (154121454667258755487) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (0 : Int) * 3549014806250000000 ≤ (154121454667258755487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154121454667258755487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F03AtanPositive.lo = N3.frac (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c2f8462ebe1fe5
  have hBridge10 : q11EdgeS001G037082F03AtanPositive.hi = N3.frac (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ae2669928618c4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701794417164 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 598485032265265318429244270430234272486118596138112106479025244443365144083802667696006248839139995342854737038839538575463136065880805608482333041023924160112748749737951232 rfl
  have hInt13 : (4564378877711892989948150144665658965064639563498821181728201000546426258333495198595322464817015157824969125390111141511716156744417976630672734641164900103013065947161624307 : Int) * 1099511627776 < ((1701794417164 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2350512566388368892265638327441749803745854223142084962366471949074441793097168638798331777337267059834379076691679329396740690356307344993261337464244914239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G037082F03AtanPositive.lo) = N3.frac (1701794417164) 1099511627776 := root129_rdn_cert (1701794417164 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701794417166 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 598485048732904760691539975725747414676683823145652817542954068336003149478776250359776576062042818237624292588822570417075700927222154959980089516856174265878453218101428223 rfl
  have hInt17 : (4564378877714575087654643944055665770310112621463978511588184054466930708055970931867340675016507643263318329111549388095573721127173109087553562799441137027389620298223124749 : Int) * 1099511627776 ≤ (1701794417166 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2350512549920729450003342622146236661555288996134544251302543125181803787702195056134561450114364236939609521141696297555128125494965995641763580988412664134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G037082F03AtanPositive.hi) = N3.frac (1701794417166) 1099511627776 := root129_rup_cert (1701794417166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082F03AtanValue.lo = N3.frac (425448604291) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G037082F03AtanValue.hi = N3.frac (850897208583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701794417164 : Int) * 274877906944 = (425448604291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082F03AtanPositive.lo) = q11EdgeS001G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701794417166 : Int) * 549755813888 = (850897208583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082F03AtanPositive.hi) = q11EdgeS001G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082F03 : EV := ⟨⟨((1313728643085 : Rat) / 274877906944), ((5254914572347 : Rat) / 1099511627776)⟩, ⟨((1951383323543 : Rat) / 1099511627776), ((243922915443 : Rat) / 137438953472)⟩, ⟨((425448604291 : Rat) / 274877906944), ((850897208583 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082F03AtU_exact : edge q11EdgeS001G037082F03U q11EdgeS001G037082Y = q11EdgeS001G037082F03 := by
  refine q11Edge082_exact q11EdgeS001G037082F03U q11EdgeS001G037082Y q11EdgeS001G037082F03LogArgument q11EdgeS001G037082F03AtanArgument q11EdgeS001G037082F03LogValue q11EdgeS001G037082F03AtanValue q11EdgeS001G037082F03
    q11EdgeS001G037082F03LogArgument_exact q11EdgeS001G037082F03AtanArgument_exact q11EdgeS001G037082F03LogValue_exact q11EdgeS001G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F03U = N3.frac (462364364001776266461) (78401692340371445000) := rfl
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
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (462364364001776266461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462364364001776266461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082F03LogValue.lo = N3.frac (1951383323543) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082F03LogValue.hi = N3.frac (243922915443) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1951383323543 : Int) * (1099511627776 : Int) = (1951383323543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) = N3.frac (1951383323543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (243922915443 : Int) * (137438953472 : Int) = (243922915443 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) = N3.frac (243922915443) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082F03AtanValue.lo = N3.frac (425448604291) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G037082F03AtanValue.hi = N3.frac (850897208583) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1951383323543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851871695767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (851871695767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462364364001776266461 : Int) * (851871695767 : Int) * (86203572365554958532419256320000 : Int) = (393875114824423598310266117770587 : Int) * 78401692340371445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (393875114824423598310266117770587) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (425448604291 : Int) * (269386163642359245413810176 : Int) = (56622127347268360635703125 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.lo) = N3.frac (56622127347268360635703125) (269386163642359245413810176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((393875114824423598310266117770587 : Int) * 269386163642359245413810176 + (56622127347268360635703125 : Int) * 86203572365554958532419256320000) * (86203572365554958532419256320000 : Int) = (411994195575549473713691117770587 : Int) * 86203572365554958532419256320000 * 269386163642359245413810176 := rfl
  have hBridge57 : ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.lo)) = N3.frac (411994195575549473713691117770587) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((243922915443 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106483961971 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (106483961971) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462364364001776266461 : Int) * (106483961971 : Int) * (10775446545694369816552407040000 : Int) = (49234389353110745334283486754631 : Int) * 78401692340371445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (49234389353110745334283486754631) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (850897208583 : Int) * (538772327284718490827620352 : Int) = (113244254694669809326640625 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.hi) = N3.frac (113244254694669809326640625) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((49234389353110745334283486754631 : Int) * 538772327284718490827620352 + (113244254694669809326640625 : Int) * 10775446545694369816552407040000) * (10775446545694369816552407040000 : Int) = (51499274447004141520816299254631 : Int) * 10775446545694369816552407040000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.hi)) = N3.frac (51499274447004141520816299254631) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86203572365554958532419256320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5254914572340 : Int) * 86203572365554958532419256320000 ≤ (411994195575549473713691117770587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15621965406274326817390316224512 rfl
  have hInt80 : (411994195575549473713691117770587 : Int) * 1099511627776 < ((5254914572340 : Int)+1) * 86203572365554958532419256320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70581606959280631715028940095487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.lo))) = N3.frac (5254914572340) 1099511627776 := root129_rdn_cert (5254914572340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10775446545694369816552407040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5254914572347 : Int)-1) * 10775446545694369816552407040000 < (51499274447004141520816299254631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3773577997734869033146600390655 rfl
  have hInt84 : (51499274447004141520816299254631 : Int) * 1099511627776 ≤ (5254914572347 : Int) * 10775446545694369816552407040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7001868547959500783405806649344 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.hi))) = N3.frac (5254914572347) 1099511627776 := root129_rup_cert (5254914572347 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082F03.g.lo = N3.frac (1313728643085) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5254914572340 : Int) * 274877906944 = (1313728643085 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.lo))) = q11EdgeS001G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082F03.g.hi = N3.frac (5254914572347) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5254914572347 : Int) * 1099511627776 = (5254914572347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F03AtanValue.hi))) = q11EdgeS001G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082F03.l.lo = N3.frac (1951383323543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1951383323543 : Int) * 1099511627776 = (1951383323543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.lo) = q11EdgeS001G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082F03.l.hi = N3.frac (243922915443) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (243922915443 : Int) * 137438953472 = (243922915443 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F03LogValue.hi) = q11EdgeS001G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082F03.a.lo = N3.frac (425448604291) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425448604291 : Int) * 274877906944 = (425448604291 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G037082F03AtanValue.lo = q11EdgeS001G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082F03.a.hi = N3.frac (850897208583) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850897208583 : Int) * 549755813888 = (850897208583 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082F03AtanValue.hi = q11EdgeS001G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082F03_exact : edge (q11EdgeS001G037082X + frequencyEdge 3) q11EdgeS001G037082Y = q11EdgeS001G037082F03 := by
  rw [q11EdgeS001G037082F03U_exact]
  exact q11EdgeS001G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
