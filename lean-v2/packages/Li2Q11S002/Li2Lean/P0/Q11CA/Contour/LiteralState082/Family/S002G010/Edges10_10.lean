/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082F01U : Rat := ((31303395489269594021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082F01LogArgument : Rat := ((981524844251881947598738223474158948441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082F01AtanArgument : Rat := ((1647547131014189159 : Rat) / 67036086000000000)
theorem q11EdgeS002G010082F01U_exact : q11EdgeS002G010082X + frequencyEdge 1 = q11EdgeS002G010082F01U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 2 + (3 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (31303395489269594021 : Int) * 8038669054133645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G010082X + frequencyEdge 1) = N3.frac (31303395489269594021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082F01U = N3.frac (31303395489269594021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31303395489269594021 : Int) * 8038669054133645000 = (31303395489269594021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X + frequencyEdge 1) = q11EdgeS002G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082F01LogArgument_exact : q11EdgeS002G010082F01U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082F01LogArgument := by
  have hBridge1 : q11EdgeS002G010082F01U = N3.frac (31303395489269594021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31303395489269594021 : Int) * (31303395489269594021 : Int) * (64620200161885910767461520986025000000 : Int) = (979902569157623965642738223474158948441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082F01U * q11EdgeS002G010082F01U) = N3.frac (979902569157623965642738223474158948441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01U ^ 2) = (q11EdgeS002G010082F01U * q11EdgeS002G010082F01U) := pow_two q11EdgeS002G010082F01U
  have hBridge8 : (q11EdgeS002G010082F01U ^ 2) = N3.frac (979902569157623965642738223474158948441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((979902569157623965642738223474158948441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082F01U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082F01LogArgument = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 = (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082F01U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082F01AtanArgument_exact : q11EdgeS002G010082F01U / q11EdgeS002G010082Y = q11EdgeS002G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G010082F01U = N3.frac (31303395489269594021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31303395489269594021 : Int) * 1607733810826729 * (67036086000000000 : Int) = (1647547131014189159 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082F01U / q11EdgeS002G010082Y) = N3.frac (1647547131014189159) (67036086000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082F01AtanArgument = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hInt10 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1647547131014189159 : Int) * 67036086000000000 = (1647547131014189159 : Int) * 67036086000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082F01U / q11EdgeS002G010082Y) = q11EdgeS002G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082F01LogK : Int := 4
def q11EdgeS002G010082F01LogDown : Rat := ((1043789303211 : Rat) / 1099511627776)
def q11EdgeS002G010082F01LogUp : Rat := ((260947325803 : Rat) / 274877906944)
def q11EdgeS002G010082F01LogY : Rat := ((-55722324565 : Rat) / 2143300930987)
theorem q11EdgeS002G010082F01LogK_exact : logRed q11EdgeS002G010082F01LogArgument = q11EdgeS002G010082F01LogK := by
  have hBridge1 : q11EdgeS002G010082F01LogArgument = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3419477100706492136548040743916538839 : Int) * 981524844251881947598738223474158948441 + (51938894034460453093374454536005299623 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082F01LogArgument.num = (981524844251881947598738223474158948441 : Int) ∧ q11EdgeS002G010082F01LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-3419477100706492136548040743916538839) (51938894034460453093374454536005299623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 981524844251881947598738223474158948441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (981524844251881947598738223474158948441 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 981524844251881947598738223474158948441 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1033923202590174572279384335776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (981524844251881947598738223474158948441 : Int) * 1 * (1033923202590174572279384335776400000000 : Int) = (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082F01LogArgument / pow2z (4 : Int)) = N3.frac (981524844251881947598738223474158948441) (1033923202590174572279384335776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1033923202590174572279384335776400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033923202590174572279384335776399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (981524844251881947598738223474158948441 : Int) * 3 ≤ (4 : Int) * 1033923202590174572279384335776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1191118277605052446321322672683123154677 rfl
  have hBridge42 : (q11EdgeS002G010082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1033923202590174572279384335776400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033923202590174572279384335776399999999 rfl
  have hInt45 : (2 : Int) * 1033923202590174572279384335776400000000 ≤ (981524844251881947598738223474158948441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 876728127575296698237445998869676845323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 125 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 981524844251881947598738223474158948441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G010082F01LogDown_exact : rdn (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK) = q11EdgeS002G010082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogArgument = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033923202590174572279384335776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981524844251881947598738223474158948441 : Int) * 1 * (1033923202590174572279384335776400000000 : Int) = (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK) = N3.frac (981524844251881947598738223474158948441) (1033923202590174572279384335776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1033923202590174572279384335776400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043789303211 : Int) * 1033923202590174572279384335776400000000 ≤ (981524844251881947598738223474158948441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687689961329266715666344574899967497216 rfl
  have hInt18 : (981524844251881947598738223474158948441 : Int) * 1099511627776 < ((1043789303211 : Int)+1) * 1033923202590174572279384335776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346233241260907856613039760876432502783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK)) = N3.frac (1043789303211) 1099511627776 := root129_rdn_cert (1043789303211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F01LogDown = N3.frac (1043789303211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043789303211 : Int) * 1099511627776 = (1043789303211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK)) = q11EdgeS002G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F01LogUp_exact : rup (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK) = q11EdgeS002G010082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogArgument = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033923202590174572279384335776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981524844251881947598738223474158948441 : Int) * 1 * (1033923202590174572279384335776400000000 : Int) = (981524844251881947598738223474158948441 : Int) * 64620200161885910767461520986025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK) = N3.frac (981524844251881947598738223474158948441) (1033923202590174572279384335776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1033923202590174572279384335776400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043789303212 : Int)-1) * 1033923202590174572279384335776400000000 < (981524844251881947598738223474158948441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687689961329266715666344574899967497215 rfl
  have hInt18 : (981524844251881947598738223474158948441 : Int) * 1099511627776 ≤ (1043789303212 : Int) * 1033923202590174572279384335776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346233241260907856613039760876432502784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK)) = N3.frac (1043789303212) 1099511627776 := root129_rup_cert (1043789303212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F01LogUp = N3.frac (260947325803) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043789303212 : Int) * 274877906944 = (260947325803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082F01LogArgument / pow2z q11EdgeS002G010082F01LogK)) = q11EdgeS002G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F01LogY_exact : logCoordinate q11EdgeS002G010082F01LogDown = q11EdgeS002G010082F01LogY := by
  have hBridge1 : q11EdgeS002G010082F01LogDown = N3.frac (1043789303211) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1043789303211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-55722324565 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082F01LogDown - (1 : Rat)) = N3.frac (-55722324565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1043789303211 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2143300930987 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082F01LogDown + (1 : Rat)) = N3.frac (2143300930987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55722324565 : Int) * 1099511627776 * (2143300930987 : Int) = (-55722324565 : Int) * 1099511627776 * (2143300930987 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082F01LogDown - (1 : Rat)) / (q11EdgeS002G010082F01LogDown + (1 : Rat))) = N3.frac (-55722324565) (2143300930987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082F01LogDown = ((q11EdgeS002G010082F01LogDown - (1 : Rat)) / (q11EdgeS002G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082F01LogDown = N3.frac (-55722324565) (2143300930987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt23 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55722324565 : Int) * 2143300930987 = (-55722324565 : Int) * 2143300930987 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082F01LogDown = q11EdgeS002G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082F01LogH0 : Rat := ((1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332 : Rat) / 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357)
def q11EdgeS002G010082F01LogH1 : Rat := ((102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191 : Rat) / 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653)
def q11EdgeS002G010082F01LogH2 : Rat := ((67211236570106280966687821165753658378146909787353963462485641080639064188512 : Rat) / 335893929137233892519712383027376182097363060225352916911354230226576751323185)
def q11EdgeS002G010082F01LogH3 : Rat := ((2090240147026335472444326217423435659205569619179839 : Rat) / 14623988774954073071876892685006035978676505173588773)
def q11EdgeS002G010082F01LogH4 : Rat := ((50559072485561495126688884 : Rat) / 454780149196204352742622731)
def q11EdgeS002G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F01LogP1 : Rat := ((3104977454927202439225 : Rat) / 4593738880769740936794169)
def q11EdgeS002G010082F01LogP2 : Rat := ((9640884995606207455034564829604789818600625 : Rat) / 21102436904695632138350494494958204875435072400561)
def q11EdgeS002G010082F01LogP3 : Rat := ((29934730556903215294542821546483652133859648067858694776109515625 : Rat) / 96939084888090589471778465520166286319585298766335618156234987078377128809)
def q11EdgeS002G010082F01LogP4 : Rat := ((92946663498504902739567234022722583824326726231176951240006263969519226893233250390625 : Rat) / 445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721)
def q11EdgeS002G010082F01LogP5 : Rat := ((288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625 : Rat) / 2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849)
def q11EdgeS002G010082F01LogP6 : Rat := ((896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625 : Rat) / 9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481)
theorem q11EdgeS002G010082F01LogH6_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 6 0 = q11EdgeS002G010082F01LogH6 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082F01LogH5_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 5 1 = q11EdgeS002G010082F01LogH5 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4593738880769740936794169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH6)) = q11EdgeS002G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 5 0 q11EdgeS002G010082F01LogH6 q11EdgeS002G010082F01LogH5 q11EdgeS002G010082F01LogH6_exact hBridge32
theorem q11EdgeS002G010082F01LogH4_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 4 2 = q11EdgeS002G010082F01LogH4 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH4 = N3.frac (50559072485561495126688884) (454780149196204352742622731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50531127688467150304735859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (1 : Int) * (50531127688467150304735859 : Int) = (3104977454927202439225 : Int) * 4593738880769740936794169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH5) = N3.frac (3104977454927202439225) (50531127688467150304735859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50531127688467150304735859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (454780149196204352742622731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50531127688467150304735859 + (3104977454927202439225 : Int) * 9) * (454780149196204352742622731 : Int) = (50559072485561495126688884 : Int) * 9 * 50531127688467150304735859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH5)) = N3.frac (50559072485561495126688884) (454780149196204352742622731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (454780149196204352742622731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (454780149196204352742622731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50559072485561495126688884 : Int) * 454780149196204352742622731 = (50559072485561495126688884 : Int) * 454780149196204352742622731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH5)) = q11EdgeS002G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 4 1 q11EdgeS002G010082F01LogH5 q11EdgeS002G010082F01LogH4 q11EdgeS002G010082F01LogH5_exact hBridge32
theorem q11EdgeS002G010082F01LogH3_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 3 3 = q11EdgeS002G010082F01LogH3 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH3 = N3.frac (2090240147026335472444326217423435659205569619179839) (14623988774954073071876892685006035978676505173588773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH4 = N3.frac (50559072485561495126688884) (454780149196204352742622731) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (454780149196204352742622731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089141253564867581696698955000862282668072167655539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (50559072485561495126688884 : Int) * (2089141253564867581696698955000862282668072167655539 : Int) = (156984780209698678232466060367625219642493074900 : Int) * 4593738880769740936794169 * 454780149196204352742622731 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH4) = N3.frac (156984780209698678232466060367625219642493074900) (2089141253564867581696698955000862282668072167655539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089141253564867581696698955000862282668072167655539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14623988774954073071876892685006035978676505173588773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2089141253564867581696698955000862282668072167655539 + (156984780209698678232466060367625219642493074900 : Int) * 7) * (14623988774954073071876892685006035978676505173588773 : Int) = (2090240147026335472444326217423435659205569619179839 : Int) * 7 * 2089141253564867581696698955000862282668072167655539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH4)) = N3.frac (2090240147026335472444326217423435659205569619179839) (14623988774954073071876892685006035978676505173588773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14623988774954073071876892685006035978676505173588773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14623988774954073071876892685006035978676505173588773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2090240147026335472444326217423435659205569619179839 : Int) * 14623988774954073071876892685006035978676505173588773 = (2090240147026335472444326217423435659205569619179839 : Int) * 14623988774954073071876892685006035978676505173588773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH4)) = q11EdgeS002G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 3 2 q11EdgeS002G010082F01LogH4 q11EdgeS002G010082F01LogH3 q11EdgeS002G010082F01LogH4_exact hBridge32
theorem q11EdgeS002G010082F01LogH2_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 2 4 = q11EdgeS002G010082F01LogH2 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH2 = N3.frac (67211236570106280966687821165753658378146909787353963462485641080639064188512) (335893929137233892519712383027376182097363060225352916911354230226576751323185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH3 = N3.frac (2090240147026335472444326217423435659205569619179839) (14623988774954073071876892685006035978676505173588773) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14623988774954073071876892685006035978676505173588773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67178785827446778503942476605475236419472612045070583382270846045315350264637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (2090240147026335472444326217423435659205569619179839 : Int) * (67178785827446778503942476605475236419472612045070583382270846045315350264637 : Int) = (6490148531900492549068912055684391734859548456676016042959007064742784775 : Int) * 4593738880769740936794169 * 14623988774954073071876892685006035978676505173588773 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH3) = N3.frac (6490148531900492549068912055684391734859548456676016042959007064742784775) (67178785827446778503942476605475236419472612045070583382270846045315350264637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67178785827446778503942476605475236419472612045070583382270846045315350264637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335893929137233892519712383027376182097363060225352916911354230226576751323185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67178785827446778503942476605475236419472612045070583382270846045315350264637 + (6490148531900492549068912055684391734859548456676016042959007064742784775 : Int) * 5) * (335893929137233892519712383027376182097363060225352916911354230226576751323185 : Int) = (67211236570106280966687821165753658378146909787353963462485641080639064188512 : Int) * 5 * 67178785827446778503942476605475236419472612045070583382270846045315350264637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH3)) = N3.frac (67211236570106280966687821165753658378146909787353963462485641080639064188512) (335893929137233892519712383027376182097363060225352916911354230226576751323185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335893929137233892519712383027376182097363060225352916911354230226576751323185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335893929137233892519712383027376182097363060225352916911354230226576751323185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67211236570106280966687821165753658378146909787353963462485641080639064188512 : Int) * 335893929137233892519712383027376182097363060225352916911354230226576751323185 = (67211236570106280966687821165753658378146909787353963462485641080639064188512 : Int) * 335893929137233892519712383027376182097363060225352916911354230226576751323185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH3)) = q11EdgeS002G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 2 3 q11EdgeS002G010082F01LogH3 q11EdgeS002G010082F01LogH2 q11EdgeS002G010082F01LogH3_exact hBridge32
theorem q11EdgeS002G010082F01LogH1_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 1 5 = q11EdgeS002G010082F01LogH1 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH1 = N3.frac (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191) (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH2 = N3.frac (67211236570106280966687821165753658378146909787353963462485641080639064188512) (335893929137233892519712383027376182097363060225352916911354230226576751323185) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335893929137233892519712383027376182097363060225352916911354230226576751323185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (67211236570106280966687821165753658378146909787353963462485641080639064188512 : Int) * (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) = (41737874853591743055297215241171048987230347254638232611757662267001740681698994209171534324636640 : Int) * 4593738880769740936794169 * 335893929137233892519712383027376182097363060225352916911354230226576751323185 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH2) = N3.frac (41737874853591743055297215241171048987230347254638232611757662267001740681698994209171534324636640) (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 + (41737874853591743055297215241171048987230347254638232611757662267001740681698994209171534324636640 : Int) * 3) * (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) = (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191 : Int) * 3 * 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH2)) = N3.frac (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191) (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191 : Int) * 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 = (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191 : Int) * 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH2)) = q11EdgeS002G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 1 4 q11EdgeS002G010082F01LogH2 q11EdgeS002G010082F01LogH1 q11EdgeS002G010082F01LogH2_exact hBridge32
theorem q11EdgeS002G010082F01LogH0_exact : hsum (q11EdgeS002G010082F01LogY ^ 2) 0 6 = q11EdgeS002G010082F01LogH0 := by
  have hBridge1 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt2 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge6 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge8 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F01LogH0 = N3.frac (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332) (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F01LogH1 = N3.frac (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191) (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653) := rfl
  have hInt19 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3104977454927202439225 : Int) * (102909004681002091436329468883130823278146373999333588659736137009872412856024654876673031029174137191 : Int) * (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) = (319530139443509436195091559595006934540290497978062332422162004934488962114968800566343220613818138140982263854779989716975 : Int) * 4593738880769740936794169 * 308601800418445499079822515003668956687477430956236851281373138042816233346028867647391578484548501653 := rfl
  have hBridge23 : ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH1) = N3.frac (319530139443509436195091559595006934540290497978062332422162004934488962114968800566343220613818138140982263854779989716975) (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 + (319530139443509436195091559595006934540290497978062332422162004934488962114968800566343220613818138140982263854779989716975 : Int) * 1) * (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) = (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332 : Int) * 1 * 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH1)) = N3.frac (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332) (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332 : Int) * 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 = (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332 : Int) * 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F01LogY ^ 2) * q11EdgeS002G010082F01LogH1)) = q11EdgeS002G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 0 5 q11EdgeS002G010082F01LogH1 q11EdgeS002G010082F01LogH0 q11EdgeS002G010082F01LogH1_exact hBridge32
theorem q11EdgeS002G010082F01LogP0_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F01LogP0 := by
  have hBridge1 : q11EdgeS002G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082F01LogP1_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F01LogP1 := by
  have hBridge1 : q11EdgeS002G010082F01LogP1 = N3.frac (3104977454927202439225) (4593738880769740936794169) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3104977454927202439225 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 1 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP0 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3104977454927202439225 : Int) * 4593738880769740936794169 = (3104977454927202439225 : Int) * 4593738880769740936794169 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP0 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 0 q11EdgeS002G010082F01LogP0 q11EdgeS002G010082F01LogP1 q11EdgeS002G010082F01LogP0_exact hBridge19
theorem q11EdgeS002G010082F01LogP2_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F01LogP2 := by
  have hBridge1 : q11EdgeS002G010082F01LogP2 = N3.frac (9640884995606207455034564829604789818600625) (21102436904695632138350494494958204875435072400561) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP1 = N3.frac (3104977454927202439225) (4593738880769740936794169) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21102436904695632138350494494958204875435072400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104977454927202439225 : Int) * (3104977454927202439225 : Int) * (21102436904695632138350494494958204875435072400561 : Int) = (9640884995606207455034564829604789818600625 : Int) * 4593738880769740936794169 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP1 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (9640884995606207455034564829604789818600625) (21102436904695632138350494494958204875435072400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21102436904695632138350494494958204875435072400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21102436904695632138350494494958204875435072400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9640884995606207455034564829604789818600625 : Int) * 21102436904695632138350494494958204875435072400561 = (9640884995606207455034564829604789818600625 : Int) * 21102436904695632138350494494958204875435072400561 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP1 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 1 q11EdgeS002G010082F01LogP1 q11EdgeS002G010082F01LogP2 q11EdgeS002G010082F01LogP1_exact hBridge19
theorem q11EdgeS002G010082F01LogP3_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F01LogP3 := by
  have hBridge1 : q11EdgeS002G010082F01LogP3 = N3.frac (29934730556903215294542821546483652133859648067858694776109515625) (96939084888090589471778465520166286319585298766335618156234987078377128809) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP2 = N3.frac (9640884995606207455034564829604789818600625) (21102436904695632138350494494958204875435072400561) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (21102436904695632138350494494958204875435072400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96939084888090589471778465520166286319585298766335618156234987078377128809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9640884995606207455034564829604789818600625 : Int) * (3104977454927202439225 : Int) * (96939084888090589471778465520166286319585298766335618156234987078377128809 : Int) = (29934730556903215294542821546483652133859648067858694776109515625 : Int) * 21102436904695632138350494494958204875435072400561 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP2 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (29934730556903215294542821546483652133859648067858694776109515625) (96939084888090589471778465520166286319585298766335618156234987078377128809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96939084888090589471778465520166286319585298766335618156234987078377128809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96939084888090589471778465520166286319585298766335618156234987078377128809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29934730556903215294542821546483652133859648067858694776109515625 : Int) * 96939084888090589471778465520166286319585298766335618156234987078377128809 = (29934730556903215294542821546483652133859648067858694776109515625 : Int) * 96939084888090589471778465520166286319585298766335618156234987078377128809 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP2 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 2 q11EdgeS002G010082F01LogP2 q11EdgeS002G010082F01LogP3 q11EdgeS002G010082F01LogP2_exact hBridge19
theorem q11EdgeS002G010082F01LogP4_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F01LogP4 := by
  have hBridge1 : q11EdgeS002G010082F01LogP4 = N3.frac (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625) (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP3 = N3.frac (29934730556903215294542821546483652133859648067858694776109515625) (96939084888090589471778465520166286319585298766335618156234987078377128809) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (96939084888090589471778465520166286319585298766335618156234987078377128809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29934730556903215294542821546483652133859648067858694776109515625 : Int) * (3104977454927202439225 : Int) * (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 : Int) = (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625 : Int) * 96939084888090589471778465520166286319585298766335618156234987078377128809 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP3 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625) (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625 : Int) * 445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 = (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625 : Int) * 445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP3 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 3 q11EdgeS002G010082F01LogP3 q11EdgeS002G010082F01LogP4 q11EdgeS002G010082F01LogP3_exact hBridge19
theorem q11EdgeS002G010082F01LogP5_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F01LogP5 := by
  have hBridge1 : q11EdgeS002G010082F01LogP5 = N3.frac (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625) (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP4 = N3.frac (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625) (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92946663498504902739567234022722583824326726231176951240006263969519226893233250390625 : Int) * (3104977454927202439225 : Int) * (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 : Int) = (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625 : Int) * 445312843316660171832355721506015810515840448710298486697508135703919528637848293863479911233114721 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP4 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625) (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625 : Int) * 2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 = (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625 : Int) * 2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP4 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 4 q11EdgeS002G010082F01LogP4 q11EdgeS002G010082F01LogP5 q11EdgeS002G010082F01LogP4_exact hBridge19
theorem q11EdgeS002G010082F01LogP6_exact : (q11EdgeS002G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F01LogP6 := by
  have hBridge1 : q11EdgeS002G010082F01LogP6 = N3.frac (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625) (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481) := rfl
  have hBridge2 : q11EdgeS002G010082F01LogP5 = N3.frac (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625) (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849) := rfl
  have hBridge3 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hInt4 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge8 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge10 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge9.trans hBridge8
  have hInt11 : (2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288597294673562858828458113318443470777914370474845094939582852876462439079817165851969406377812684072265625 : Int) * (3104977454927202439225 : Int) * (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 : Int) = (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625 : Int) * 2045650922449865508274814320396744002822255175727116754785985565401143807221380522528555299213777262137093097162010340861849 * 4593738880769740936794169 := rfl
  have hBridge15 : (q11EdgeS002G010082F01LogP5 * (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625) (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625 : Int) * 9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 = (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625 : Int) * 9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 := rfl
  have hBridge19 : (q11EdgeS002G010082F01LogP5 * (q11EdgeS002G010082F01LogY ^ 2)) = q11EdgeS002G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01LogY ^ 2) 5 q11EdgeS002G010082F01LogP5 q11EdgeS002G010082F01LogP6 q11EdgeS002G010082F01LogP5_exact hBridge19
def q11EdgeS002G010082F01LogPositive : QI := ⟨((747827409745 : Rat) / 274877906944), ((2991309638983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082F01LogPositive_exact : logPos q11EdgeS002G010082F01LogArgument q11EdgeS002G010082F01LogK = q11EdgeS002G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082F01LogArgument q11EdgeS002G010082F01LogK q11EdgeS002G010082F01LogDown q11EdgeS002G010082F01LogUp q11EdgeS002G010082F01LogY q11EdgeS002G010082F01LogH0 q11EdgeS002G010082F01LogP6 q11EdgeS002G010082F01LogPositive
    q11EdgeS002G010082F01LogDown_exact q11EdgeS002G010082F01LogUp_exact q11EdgeS002G010082F01LogY_exact q11EdgeS002G010082F01LogH0_exact q11EdgeS002G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01LogDown = N3.frac (1043789303211) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082F01LogUp = N3.frac (260947325803) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G010082F01LogY = N3.frac (-55722324565) (2143300930987) := rfl
  have hBridge7 : q11EdgeS002G010082F01LogH0 = N3.frac (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332) (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357) := rfl
  have hBridge8 : q11EdgeS002G010082F01LogP6 = N3.frac (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625) (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1043789303211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043789303210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2143300930987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143300930986 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55722324565 : Int) * 1 < (0 : Int) * 2143300930987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55722324564 rfl
  have hBridge16 : q11EdgeS002G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082F01LogY) = N3.frac (55722324565) (2143300930987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55722324565) (2143300930987))
  have hInt18 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55722324565 : Int) * (1417955619397200306670641415594538600890363127276869973399110158827927147366531670912855165575761460799146498597127946206978332 : Int) * (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) = (-79011783242816405140619015516489932360233812158830153275048132552398456491732462784957885367049395215668565469812480595377107283626325580 : Int) * 2143300930987 * 1417636089257756797234446324034943593955822836778891911066687996822992658404416702112288822355147642661005516333273166217261357 := rfl
  have hBridge22 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0) = N3.frac (-79011783242816405140619015516489932360233812158830153275048132552398456491732462784957885367049395215668565469812480595377107283626325580) (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-79011783242816405140619015516489932360233812158830153275048132552398456491732462784957885367049395215668565469812480595377107283626325580 : Int) * (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) = (-158023566485632810281238031032979864720467624317660306550096265104796912983464925569915770734098790431337130939624961190754214567252651160 : Int) * 1 * 3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) = N3.frac (-158023566485632810281238031032979864720467624317660306550096265104796912983464925569915770734098790431337130939624961190754214567252651160) (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20140997885981199851247289088595400158028452889511661651513640277034752789167481618763607542390303675593522119709767669815330009736143280042602375969766934950747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55722324565 : Int) * (896088093514395082089210878264254787653534206752554506492350943878422845811721087516443148945844598743192864916167743672119140625 : Int) * (20140997885981199851247289088595400158028452889511661651513640277034752789167481618763607542390303675593522119709767669815330009736143280042602375969766934950747 : Int) = (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 2143300930987 * 9397186178940433293533391705231958512220917964118839635332190872964292698530077493744390367088857831679669657886974237201906331285855286342577758481 := rfl
  have hBridge32 : ((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) = N3.frac (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125) (20140997885981199851247289088595400158028452889511661651513640277034752789167481618763607542390303675593522119709767669815330009736143280042602375969766934950747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2143300930987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55722324565 : Int) * (-55722324565 : Int) * (4593738880769740936794169 : Int) = (3104977454927202439225 : Int) * 2143300930987 * 2143300930987 := rfl
  have hBridge37 : (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) = N3.frac (3104977454927202439225) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082F01LogY ^ 2) = (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogY) := pow_two q11EdgeS002G010082F01LogY
  have hBridge39 : (q11EdgeS002G010082F01LogY ^ 2) = N3.frac (3104977454927202439225) (4593738880769740936794169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4593738880769740936794169 - (3104977454927202439225 : Int) * 1) * (4593738880769740936794169 : Int) = (4590633903314813734354944 : Int) * 1 * 4593738880769740936794169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2)) = N3.frac (4590633903314813734354944) (4593738880769740936794169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20140997885981199851247289088595400158028452889511661651513640277034752789167481618763607542390303675593522119709767669815330009736143280042602375969766934950747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4593738880769740936794169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20127384281468870860992659535042545106137946850466179431424809030938592655485433325194691189705991948770547984664958954511315473162649408053123893189027741827072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4590633903314813734354944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 4593738880769740936794169 * (20127384281468870860992659535042545106137946850466179431424809030938592655485433325194691189705991948770547984664958954511315473162649408053123893189027741827072 : Int) = (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 20140997885981199851247289088595400158028452889511661651513640277034752789167481618763607542390303675593522119709767669815330009736143280042602375969766934950747 * (4590633903314813734354944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))) = N3.frac (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125) (20127384281468870860992659535042545106137946850466179431424809030938592655485433325194691189705991948770547984664958954511315473162649408053123893189027741827072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20127384281468870860992659535042545106137946850466179431424809030938592655485433325194691189705991948770547984664958954511315473162649408053123893189027741827072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * (10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 : Int) = (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 1 * 20127384281468870860992659535042545106137946850466179431424809030938592655485433325194691189705991948770547984664958954511315473162649408053123893189027741827072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2)))) = N3.frac (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125) (10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G010082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260947325803 : Int) * 1099511627776 - (1043789303211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043789303211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1043789303211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1043789303211 : Int) = (1 : Int) * 1099511627776 * (1043789303211 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) / q11EdgeS002G010082F01LogDown) = N3.frac (1) (1043789303211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-158023566485632810281238031032979864720467624317660306550096265104796912983464925569915770734098790431337130939624961190754214567252651160 : Int) * 10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 - (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359) * (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) = (-120904723638611421739475502645148126709423944042977344776866855623607770032660820002457460942918140186412091376872269905384298136462150817300527959010260401727715 : Int) * 3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 * 10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) = N3.frac (-120904723638611421739475502645148126709423944042977344776866855623607770032660820002457460942918140186412091376872269905384298136462150817300527959010260401727715) (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-120904723638611421739475502645148126709423944042977344776866855623607770032660820002457460942918140186412091376872269905384298136462150817300527959010260401727715 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) * (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Int) = (3015789033126052814425389802991450526790580176684400317565980883885837819170960251734341621504509985086700983846704783409913568795278841580640845695419230695891700566938915378369 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogK : Rat) * L2.lo)) = N3.frac (3015789033126052814425389802991450526790580176684400317565980883885837819170960251734341621504509985086700983846704783409913568795278841580640845695419230695891700566938915378369) (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-158023566485632810281238031032979864720467624317660306550096265104796912983464925569915770734098790431337130939624961190754214567252651160 : Int) * 10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 + (49932111585641194263814826843369509115485387837995656853620178984677577714631673319846014919930990339220383903250900528881547695255126953125 : Int) * 3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359) * (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) = (-120904723638611421716406867092581894959541494041340631565512606442453776566288297311536420038758307112643232483864152368664480773160234772957252923802391749383965 : Int) * 3038420749906919973323816193209574479245546792217834377259475991833378263005652387589960882367221800467171521198647011718441463567598969359 * 10063692140734435430496329767521272553068973425233089715712404515469296327742716662597345594852995974385273992332479477255657736581324704026561946594513870913536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) = N3.frac (-120904723638611421716406867092581894959541494041340631565512606442453776566288297311536420038758307112643232483864152368664480773160234772957252923802391749383965) (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043789303211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-120904723638611421716406867092581894959541494041340631565512606442453776566288297311536420038758307112643232483864152368664480773160234772957252923802391749383965 : Int) * 1043789303211 + (1 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) * (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) = (-120904723636384235753341178972344671199712102738951579110905535558908351415820624100518766506113067945038066285185156877648671128824646959220597895127795724506909 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 * 1043789303211 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) / q11EdgeS002G010082F01LogDown)) = N3.frac (-120904723636384235753341178972344671199712102738951579110905535558908351415820624100518766506113067945038066285185156877648671128824646959220597895127795724506909) (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-120904723636384235753341178972344671199712102738951579110905535558908351415820624100518766506113067945038066285185156877648671128824646959220597895127795724506909 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816) * (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Int) = (3015789033127114819466241956393226875785545944549207170624317643219264673072898908385949289543659909573630864189823108313433971787790931736749777147447318647428522522931294956351 : Int) * 2324712884509654584444652176297413959758932861228843724329565443073407451708567549059986832411042070082998292228802759246056937150286006630135809663332704181026816 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) / q11EdgeS002G010082F01LogDown)) + ((q11EdgeS002G010082F01LogK : Rat) * L2.hi)) = N3.frac (3015789033127114819466241956393226875785545944549207170624317643219264673072898908385949289543659909573630864189823108313433971787790931736749777147447318647428522522931294956351) (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991309638980 : Int) * 1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 ≤ (3015789033126052814425389802991450526790580176684400317565980883885837819170960251734341621504509985086700983846704783409913568795278841580640845695419230695891700566938915378369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099055039830276551780211943180698295383103255430998747983541139786574047395211681793550813047965455097116029333332819679332285923377606194257138339016410323788897230418129977344 rfl
  have hInt115 : (3015789033126052814425389802991450526790580176684400317565980883885837819170960251734341621504509985086700983846704783409913568795278841580640845695419230695891700566938915378369 : Int) * 1099511627776 < ((2991309638980 : Int)+1) * 1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9454445657496668494070596328795513248284865806204718589013182968003327877809801179541663039147958753190620937512001891091287165404707453077823391622429484211102769581870022655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogK : Rat) * L2.lo))) = N3.frac (2991309638980) 1099511627776 := root129_rdn_cert (2991309638980 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991309638983 : Int)-1) * 1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 < (3015789033127114819466241956393226875785545944549207170624317643219264673072898908385949289543659909573630864189823108313433971787790931736749777147447318647428522522931294956351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49722960028398676173616077514783732551861922968485956711353356228528753957085528896549428805493000231437543235799623662954926649210150090993454944883240342866404469066879205375 rfl
  have hInt119 : (3015789033127114819466241956393226875785545944549207170624317643219264673072898908385949289543659909573630864189823108313433971787790931736749777147447318647428522522931294956351 : Int) * 1099511627776 ≤ (2991309638983 : Int) * 1108509485487773220274282539509493808631388121237203466572554322754577375273021482973092476087113413850306650270844821570423573088782313647334961730638839808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058786525459374544100666461994710076079526198268717509861200966526048621315935954076543047281620413618869107035045197907468646439572163556341506785755599465133595530933120794624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) / q11EdgeS002G010082F01LogDown)) + ((q11EdgeS002G010082F01LogK : Rat) * L2.hi))) = N3.frac (2991309638983) 1099511627776 := root129_rup_cert (2991309638983 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082F01LogPositive.lo = N3.frac (747827409745) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G010082F01LogPositive.hi = N3.frac (2991309638983) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991309638980 : Int) * 274877906944 = (747827409745 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogK : Rat) * L2.lo))) = q11EdgeS002G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991309638983 : Int) * 1099511627776 = (2991309638983 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082F01LogY * q11EdgeS002G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F01LogY) * q11EdgeS002G010082F01LogP6) / ((1 : Rat) - (q11EdgeS002G010082F01LogY ^ 2))))) + ((q11EdgeS002G010082F01LogUp - q11EdgeS002G010082F01LogDown) / q11EdgeS002G010082F01LogDown)) + ((q11EdgeS002G010082F01LogK : Rat) * L2.hi))) = q11EdgeS002G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082F01LogValue : QI := ⟨((747827409745 : Rat) / 274877906944), ((2991309638983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082F01LogValue_exact : logI q11EdgeS002G010082F01LogArgument = q11EdgeS002G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082F01LogArgument q11EdgeS002G010082F01LogK q11EdgeS002G010082F01LogPositive q11EdgeS002G010082F01LogValue q11EdgeS002G010082F01LogK_exact q11EdgeS002G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01LogArgument = N3.frac (981524844251881947598738223474158948441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (981524844251881947598738223474158948441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981524844251881947598738223474158948440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F01LogPositive.lo = N3.frac (747827409745) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G010082F01LogPositive.hi = N3.frac (2991309638983) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082F01LogValue.lo = N3.frac (747827409745) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G010082F01LogValue.hi = N3.frac (2991309638983) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747827409745 : Int) * 274877906944 = (747827409745 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G010082F01LogPositive.lo = q11EdgeS002G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2991309638983 : Int) * 1099511627776 = (2991309638983 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082F01LogPositive.hi = q11EdgeS002G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082F01AtanMagnitude : Rat := ((1647547131014189159 : Rat) / 67036086000000000)
def q11EdgeS002G010082F01AtanReduced : Rat := ((67036086000000000 : Rat) / 1647547131014189159)
def q11EdgeS002G010082F01AtanRatio : Rat := ((67036086000000000 : Rat) / 1647547131014189159)
def q11EdgeS002G010082F01AtanDown : Rat := ((22368694239 : Rat) / 549755813888)
def q11EdgeS002G010082F01AtanUp : Rat := ((44737388479 : Rat) / 1099511627776)
def q11EdgeS002G010082F01AtanIndex : Nat := 0
theorem q11EdgeS002G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082F01AtanArgument = q11EdgeS002G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082F01AtanArgument = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67036086000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67036085999999999 rfl
  have hInt5 : (0 : Int) * 67036086000000000 ≤ (1647547131014189159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1647547131014189159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082F01AtanMagnitude = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hInt8 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1647547131014189159 : Int) * 67036086000000000 = (1647547131014189159 : Int) * 67036086000000000 := rfl
  have hBridge11 : q11EdgeS002G010082F01AtanArgument = q11EdgeS002G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082F01AtanMagnitude = q11EdgeS002G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G010082F01AtanMagnitude = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67036086000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67036085999999999 rfl
  have hInt5 : (1 : Int) * 67036086000000000 < (1647547131014189159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580511045014189158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67036086000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67036086000000000 * (1647547131014189159 : Int) = (67036086000000000 : Int) * 1 * (1647547131014189159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082F01AtanMagnitude) = N3.frac (67036086000000000) (1647547131014189159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082F01AtanReduced = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hInt14 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67036086000000000 : Int) * 1647547131014189159 = (67036086000000000 : Int) * 1647547131014189159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082F01AtanMagnitude) = q11EdgeS002G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082F01AtanIndex_exact : atIdx q11EdgeS002G010082F01AtanReduced = q11EdgeS002G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G010082F01AtanReduced = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1647547131014189159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647547131014189158 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67036086000000000 : Int) * 8 < (1 : Int) * 1647547131014189159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111258443014189158 rfl
  have hBridge13 : q11EdgeS002G010082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082F01AtanIndex]
theorem q11EdgeS002G010082F01AtanRatio_exact : (q11EdgeS002G010082F01AtanReduced - (q11EdgeS002G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082F01AtanReduced * ((q11EdgeS002G010082F01AtanIndex : Rat) / 4)) = q11EdgeS002G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G010082F01AtanReduced = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67036086000000000 : Int) * 1 - (0 : Int) * 1647547131014189159) * (1647547131014189159 : Int) = (67036086000000000 : Int) * 1647547131014189159 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082F01AtanReduced - ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (67036086000000000) (1647547131014189159) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67036086000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1647547131014189159 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082F01AtanReduced * ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082F01AtanReduced * ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67036086000000000 : Int) * 1 * (1647547131014189159 : Int) = (67036086000000000 : Int) * 1647547131014189159 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F01AtanReduced - ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F01AtanReduced * ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67036086000000000) (1647547131014189159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082F01AtanRatio = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hInt35 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1647547131014189159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67036086000000000 : Int) * 1647547131014189159 = (67036086000000000 : Int) * 1647547131014189159 := rfl
  have hBridge38 : ((q11EdgeS002G010082F01AtanReduced - ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F01AtanReduced * ((q11EdgeS002G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082F01AtanDown_exact : rdn q11EdgeS002G010082F01AtanRatio = q11EdgeS002G010082F01AtanDown := by
  have hBridge1 : q11EdgeS002G010082F01AtanRatio = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hInt2 : 0 < (1647547131014189159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44737388478 : Int) * 1647547131014189159 ≤ (67036086000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1595782199640889998 rfl
  have hInt4 : (67036086000000000 : Int) * 1099511627776 < ((44737388478 : Int)+1) * 1647547131014189159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51764931373299160 rfl
  have hBridge5 : (rdn q11EdgeS002G010082F01AtanRatio) = N3.frac (44737388478) 1099511627776 := root129_rdn_cert (44737388478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44737388478 : Int) * 549755813888 = (22368694239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082F01AtanRatio) = q11EdgeS002G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082F01AtanUp_exact : rup q11EdgeS002G010082F01AtanRatio = q11EdgeS002G010082F01AtanUp := by
  have hBridge1 : q11EdgeS002G010082F01AtanRatio = N3.frac (67036086000000000) (1647547131014189159) := rfl
  have hInt2 : 0 < (1647547131014189159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44737388479 : Int)-1) * 1647547131014189159 < (67036086000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1595782199640889997 rfl
  have hInt4 : (67036086000000000 : Int) * 1099511627776 ≤ (44737388479 : Int) * 1647547131014189159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51764931373299161 rfl
  have hBridge5 : (rup q11EdgeS002G010082F01AtanRatio) = N3.frac (44737388479) 1099511627776 := root129_rup_cert (44737388479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F01AtanUp = N3.frac (44737388479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44737388479 : Int) * 1099511627776 = (44737388479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082F01AtanRatio) = q11EdgeS002G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082F01AtanH0 : Rat := ((970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G010082F01AtanH1 : Rat := ((3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G010082F01AtanH2 : Rat := ((2123227350340051198440656865948246986627452089370677886870803825304474013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G010082F01AtanH3 : Rat := ((1003490322226145193556180450752861600257610181511 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G010082F01AtanH4 : Rat := ((3320042777602609384339895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F01AtanP1 : Rat := ((500358481957871789121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082F01AtanP2 : Rat := ((250358610467185908712190134795865493952641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082F01AtanP3 : Rat := ((125269054278443291757887006069910249113699973504405640713018561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082F01AtanP4 : Rat := ((62679433835060129651804297705645891719605632154839251367673051352269248141550874881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082F01AtanP5 : Rat := ((31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082F01AtanP6 : Rat := ((15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082F01AtanH6_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 6 0 = q11EdgeS002G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082F01AtanH5_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 5 1 = q11EdgeS002G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-500358481957871789121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH6)) = q11EdgeS002G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 5 0 q11EdgeS002G010082F01AtanH6 q11EdgeS002G010082F01AtanH5 q11EdgeS002G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6d30cdc7364ee68 : q11EdgeS002G010082F01AtanH4 = N3.frac (3320042777602609384339895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanH4_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 4 2 = q11EdgeS002G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH4 = N3.frac (3320042777602609384339895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6d30cdc7364ee68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-500358481957871789121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-500358481957871789121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH5) = N3.frac (-500358481957871789121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-500358481957871789121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320042777602609384339895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH5)) = N3.frac (3320042777602609384339895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320042777602609384339895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320042777602609384339895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH5)) = q11EdgeS002G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 4 1 q11EdgeS002G010082F01AtanH5 q11EdgeS002G010082F01AtanH4 q11EdgeS002G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_baf30ff81524a6c3 : q11EdgeS002G010082F01AtanH3 = N3.frac (1003490322226145193556180450752861600257610181511) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanH3_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 3 3 = q11EdgeS002G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH3 = N3.frac (1003490322226145193556180450752861600257610181511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_baf30ff81524a6c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH4 = N3.frac (3320042777602609384339895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6d30cdc7364ee68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-500358481957871789121 : Int) * (3320042777602609384339895 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-184579062692937529836124534226139393691920255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH4) = N3.frac (-184579062692937529836124534226139393691920255) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-184579062692937529836124534226139393691920255 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003490322226145193556180450752861600257610181511 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH4)) = N3.frac (1003490322226145193556180450752861600257610181511) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003490322226145193556180450752861600257610181511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003490322226145193556180450752861600257610181511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH4)) = q11EdgeS002G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 3 2 q11EdgeS002G010082F01AtanH4 q11EdgeS002G010082F01AtanH3 q11EdgeS002G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d897acf84bf76181 : q11EdgeS002G010082F01AtanH2 = N3.frac (2123227350340051198440656865948246986627452089370677886870803825304474013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanH2_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 2 4 = q11EdgeS002G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH2 = N3.frac (2123227350340051198440656865948246986627452089370677886870803825304474013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d897acf84bf76181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH3 = N3.frac (1003490322226145193556180450752861600257610181511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_baf30ff81524a6c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-500358481957871789121 : Int) * (1003490322226145193556180450752861600257610181511 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-502104894288489617849587926615370545497894811560234423850727125141831 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH3) = N3.frac (-502104894288489617849587926615370545497894811560234423850727125141831) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-502104894288489617849587926615370545497894811560234423850727125141831 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123227350340051198440656865948246986627452089370677886870803825304474013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH3)) = N3.frac (2123227350340051198440656865948246986627452089370677886870803825304474013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123227350340051198440656865948246986627452089370677886870803825304474013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123227350340051198440656865948246986627452089370677886870803825304474013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH3)) = q11EdgeS002G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 2 3 q11EdgeS002G010082F01AtanH3 q11EdgeS002G010082F01AtanH2 q11EdgeS002G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6df1306327a33eab : q11EdgeS002G010082F01AtanH1 = N3.frac (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanH1_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 1 5 = q11EdgeS002G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH1 = N3.frac (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6df1306327a33eab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH2 = N3.frac (2123227350340051198440656865948246986627452089370677886870803825304474013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d897acf84bf76181
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-500358481957871789121 : Int) * (2123227350340051198440656865948246986627452089370677886870803825304474013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1062374813867582431894861747281177684374039243612223128154166059731864475972461508398160612573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH2) = N3.frac (-1062374813867582431894861747281177684374039243612223128154166059731864475972461508398160612573) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1062374813867582431894861747281177684374039243612223128154166059731864475972461508398160612573 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH2)) = N3.frac (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH2)) = q11EdgeS002G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 1 4 q11EdgeS002G010082F01AtanH2 q11EdgeS002G010082F01AtanH1 q11EdgeS002G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2fe3dfd124c104f : q11EdgeS002G010082F01AtanH0 = N3.frac (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanH0_exact : hsum (-q11EdgeS002G010082F01AtanDown ^ 2) 0 6 = q11EdgeS002G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge8 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (-500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F01AtanH0 = N3.frac (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2fe3dfd124c104f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F01AtanH1 = N3.frac (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6df1306327a33eab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-500358481957871789121 : Int) * (3209137128798828431306203527552209451798601480344598160418705544834689541046874067657775844219241 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-535239660720141690521715882035620063139462413320142501148619061975944500523496069719563859921254869194260520680892387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH1) = N3.frac (-535239660720141690521715882035620063139462413320142501148619061975944500523496069719563859921254869194260520680892387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-535239660720141690521715882035620063139462413320142501148619061975944500523496069719563859921254869194260520680892387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH1)) = N3.frac (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F01AtanDown ^ 2)) * q11EdgeS002G010082F01AtanH1)) = q11EdgeS002G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F01AtanDown ^ 2) 0 5 q11EdgeS002G010082F01AtanH1 q11EdgeS002G010082F01AtanH0 q11EdgeS002G010082F01AtanH1_exact hBridge33
theorem q11EdgeS002G010082F01AtanP0_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dab6d1c862414cd8 : q11EdgeS002G010082F01AtanP1 = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP1_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP1 = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dab6d1c862414cd8
  have hBridge2 : q11EdgeS002G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP0 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500358481957871789121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (500358481957871789121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP0 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 0 q11EdgeS002G010082F01AtanP0 q11EdgeS002G010082F01AtanP1 q11EdgeS002G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3937a46fa6a8160 : q11EdgeS002G010082F01AtanP2 = N3.frac (250358610467185908712190134795865493952641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP2_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP2 = N3.frac (250358610467185908712190134795865493952641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3937a46fa6a8160
  have hBridge2 : q11EdgeS002G010082F01AtanP1 = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dab6d1c862414cd8
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (500358481957871789121 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (250358610467185908712190134795865493952641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP1 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (250358610467185908712190134795865493952641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250358610467185908712190134795865493952641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (250358610467185908712190134795865493952641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP1 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 1 q11EdgeS002G010082F01AtanP1 q11EdgeS002G010082F01AtanP2 q11EdgeS002G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49646aa07d431819 : q11EdgeS002G010082F01AtanP3 = N3.frac (125269054278443291757887006069910249113699973504405640713018561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP3_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP3 = N3.frac (125269054278443291757887006069910249113699973504405640713018561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_49646aa07d431819
  have hBridge2 : q11EdgeS002G010082F01AtanP2 = N3.frac (250358610467185908712190134795865493952641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3937a46fa6a8160
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250358610467185908712190134795865493952641 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (125269054278443291757887006069910249113699973504405640713018561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP2 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (125269054278443291757887006069910249113699973504405640713018561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125269054278443291757887006069910249113699973504405640713018561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (125269054278443291757887006069910249113699973504405640713018561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP2 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 2 q11EdgeS002G010082F01AtanP2 q11EdgeS002G010082F01AtanP3 q11EdgeS002G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_174ae2f8d6cee460 : q11EdgeS002G010082F01AtanP4 = N3.frac (62679433835060129651804297705645891719605632154839251367673051352269248141550874881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP4_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP4 = N3.frac (62679433835060129651804297705645891719605632154839251367673051352269248141550874881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_174ae2f8d6cee460
  have hBridge2 : q11EdgeS002G010082F01AtanP3 = N3.frac (125269054278443291757887006069910249113699973504405640713018561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_49646aa07d431819
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125269054278443291757887006069910249113699973504405640713018561 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (62679433835060129651804297705645891719605632154839251367673051352269248141550874881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP3 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (62679433835060129651804297705645891719605632154839251367673051352269248141550874881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62679433835060129651804297705645891719605632154839251367673051352269248141550874881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (62679433835060129651804297705645891719605632154839251367673051352269248141550874881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP3 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 3 q11EdgeS002G010082F01AtanP3 q11EdgeS002G010082F01AtanP4 q11EdgeS002G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9bebb37cce1500d1 : q11EdgeS002G010082F01AtanP5 = N3.frac (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP5_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP5 = N3.frac (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bebb37cce1500d1
  have hBridge2 : q11EdgeS002G010082F01AtanP4 = N3.frac (62679433835060129651804297705645891719605632154839251367673051352269248141550874881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_174ae2f8d6cee460
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62679433835060129651804297705645891719605632154839251367673051352269248141550874881 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP4 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP4 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 4 q11EdgeS002G010082F01AtanP4 q11EdgeS002G010082F01AtanP5 q11EdgeS002G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14f6788c4c110476 : q11EdgeS002G010082F01AtanP6 = N3.frac (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanP6_exact : (q11EdgeS002G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G010082F01AtanP6 = N3.frac (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14f6788c4c110476
  have hBridge2 : q11EdgeS002G010082F01AtanP5 = N3.frac (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bebb37cce1500d1
  have hBridge3 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22368694239 : Int) * (22368694239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (500358481957871789121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F01AtanDown ^ 2) = (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanDown) := pow_two q11EdgeS002G010082F01AtanDown
  have hBridge10 : (q11EdgeS002G010082F01AtanDown ^ 2) = N3.frac (500358481957871789121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31362186363689552444920246115456768913776297748382210758210140684965668784493921880335056542906287969601 : Int) * (500358481957871789121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F01AtanP5 * (q11EdgeS002G010082F01AtanDown ^ 2)) = N3.frac (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F01AtanP5 * (q11EdgeS002G010082F01AtanDown ^ 2)) = q11EdgeS002G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F01AtanDown ^ 2) 5 q11EdgeS002G010082F01AtanP5 q11EdgeS002G010082F01AtanP6 q11EdgeS002G010082F01AtanP5_exact hBridge19
def q11EdgeS002G010082F01AtanSeries : QI := ⟨((85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Rat) / (5005 * 2 ^ 507)), ((85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G010082F01AtanShifted : QI := ⟨((85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Rat) / (5005 * 2 ^ 507)), ((85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G010082F01AtanPositive : QI := ⟨((61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G010082F01AtanValue : QI := ⟨((1682396101493 : Rat) / 1099511627776), ((1682396101495 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_67be86ea639e2298 : q11EdgeS002G010082F01AtanSeries.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e4cf23fb847395d : q11EdgeS002G010082F01AtanSeries.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanSeries_exact : atser q11EdgeS002G010082F01AtanRatio = q11EdgeS002G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082F01AtanRatio q11EdgeS002G010082F01AtanDown q11EdgeS002G010082F01AtanUp q11EdgeS002G010082F01AtanH0 q11EdgeS002G010082F01AtanP6 q11EdgeS002G010082F01AtanSeries
    q11EdgeS002G010082F01AtanDown_exact q11EdgeS002G010082F01AtanUp_exact q11EdgeS002G010082F01AtanH0_exact q11EdgeS002G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01AtanDown = N3.frac (22368694239) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082F01AtanUp = N3.frac (44737388479) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082F01AtanH0 = N3.frac (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2fe3dfd124c104f
  have hBridge7 : q11EdgeS002G010082F01AtanP6 = N3.frac (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14f6788c4c110476
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22368694239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22368694239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22368694239 : Int) * (970330193018439826100033832185503024094025313210948463397097330418638639949167773395527956660443066520281053160479053853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (21705019398499332958851988619712954274369102217941913484916553424257681603653744425597003672513894501259704570491660554401771852867 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) = N3.frac (21705019398499332958851988619712954274369102217941913484916553424257681603653744425597003672513894501259704570491660554401771852867) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22368694239 : Int) * (15692335959815571579843671303507615469633353886753001291006356374221762967751672690842606996924250651508473694563548330510721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) = N3.frac (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat)) = N3.frac (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21705019398499332958851988619712954274369102217941913484916553424257681603653744425597003672513894501259704570491660554401771852867 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) - ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat))) = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21705019398499332958851988619712954274369102217941913484916553424257681603653744425597003672513894501259704570491660554401771852867 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (351017064980779111500541258807380418648214882528860118394093446340435277405170383702264651187840576267789592191266689160093232760436319 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85279214689767252926515382666777462790335805998358344066871631910095537239284677974441282912369294451228947791341652225041883807980979554743432603709654239 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) + ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat))) = N3.frac (85279214689767252926515382666777462790335805998358344066871631910095537239284677974441282912369294451228947791341652225041883807980979554743432603709654239) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44737388479 : Int) * 549755813888 - (22368694239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G010082F01AtanUp - q11EdgeS002G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((85279214689767252926515382666777462790335805998358344066871631910095537239284677974441282912369294451228947791341652225041883807980979554743432603709654239 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) + ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F01AtanUp - q11EdgeS002G010082F01AtanDown)) = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082F01AtanSeries.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67be86ea639e2298
  have hBridge52 : q11EdgeS002G010082F01AtanSeries.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e4cf23fb847395d
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) - ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat))) = q11EdgeS002G010082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanH0) + ((q11EdgeS002G010082F01AtanDown * q11EdgeS002G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F01AtanUp - q11EdgeS002G010082F01AtanDown)) = q11EdgeS002G010082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e719528381c5b4a : q11EdgeS002G010082F01AtanShifted.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f08f750a7279b5fc : q11EdgeS002G010082F01AtanShifted.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanShifted_exact : atanS q11EdgeS002G010082F01AtanReduced = q11EdgeS002G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082F01AtanReduced q11EdgeS002G010082F01AtanRatio q11EdgeS002G010082F01AtanIndex q11EdgeS002G010082F01AtanSeries q11EdgeS002G010082F01AtanShifted
    q11EdgeS002G010082F01AtanIndex_exact q11EdgeS002G010082F01AtanRatio_exact q11EdgeS002G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01AtanSeries.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67be86ea639e2298
  have hBridge5 : q11EdgeS002G010082F01AtanSeries.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e4cf23fb847395d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082F01AtanSeries.lo) = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082F01AtanSeries.hi) = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082F01AtanShifted.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e719528381c5b4a
  have hBridge17 : q11EdgeS002G010082F01AtanShifted.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08f750a7279b5fc
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082F01AtanSeries.lo) = q11EdgeS002G010082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082F01AtanSeries.hi) = q11EdgeS002G010082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7fd58ea73830b246 : q11EdgeS002G010082F01AtanPositive.lo = N3.frac (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3eef2fcf390a2897 : q11EdgeS002G010082F01AtanPositive.hi = N3.frac (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F01AtanPositive_exact : atanP q11EdgeS002G010082F01AtanMagnitude = q11EdgeS002G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082F01AtanMagnitude q11EdgeS002G010082F01AtanReduced q11EdgeS002G010082F01AtanShifted q11EdgeS002G010082F01AtanPositive
    q11EdgeS002G010082F01AtanReduced_exact q11EdgeS002G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01AtanMagnitude = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67036086000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67036085999999999 rfl
  have hInt7 : (1 : Int) * 67036086000000000 < (1647547131014189159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580511045014189158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082F01AtanShifted.lo = N3.frac (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e719528381c5b4a
  have hBridge24 : q11EdgeS002G010082F01AtanShifted.hi = N3.frac (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08f750a7279b5fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (85279214691674522396038275869666243812688686535500889685040355129095791216692513124928700750345628929480019241006561134986053747872546585782841523138118879 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F01AtanShifted.hi) = N3.frac (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (85279214689767252656232242631577546934919036716675421707746172362873246075832724292306119310388099000485166376704408498843897820705628901471643378173688609 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F01AtanShifted.lo) = N3.frac (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082F01AtanPositive.lo = N3.frac (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd58ea73830b246
  have hBridge46 : q11EdgeS002G010082F01AtanPositive.hi = N3.frac (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3eef2fcf390a2897
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F01AtanShifted.hi) = q11EdgeS002G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F01AtanShifted.lo) = q11EdgeS002G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082F01AtanValue_exact : atanI q11EdgeS002G010082F01AtanArgument = q11EdgeS002G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082F01AtanArgument q11EdgeS002G010082F01AtanMagnitude q11EdgeS002G010082F01AtanPositive q11EdgeS002G010082F01AtanValue
    q11EdgeS002G010082F01AtanMagnitude_exact q11EdgeS002G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01AtanArgument = N3.frac (1647547131014189159) (67036086000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67036086000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67036085999999999 rfl
  have hInt7 : (0 : Int) * 67036086000000000 ≤ (1647547131014189159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1647547131014189159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F01AtanPositive.lo = N3.frac (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd58ea73830b246
  have hBridge10 : q11EdgeS002G010082F01AtanPositive.hi = N3.frac (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3eef2fcf390a2897
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1682396101493 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16138841795461846499291598355850893352572888969334571503290078975989011456827270233533921541756801551421765409591243544620592110073952830677764538742451749133473697234944 rfl
  have hInt13 : (61202673340276856674196572538674065972551718442733251755886074027970818066927985079478491266680283333540230145153878340467281155178502745838265428382839750910145859733469 : Int) * 1099511627776 < ((1682396101493 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23859498030026898762954530630042987889722749313003170858438127316298951558322622703943536495575108376654865093481115233214203712709632111294670228310348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G010082F01AtanPositive.lo) = N3.frac (1682396101493) 1099511627776 := root129_rdn_cert (1682396101493 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1682396101495 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16138847683603322059591028106341025074947116417755880441243661429868380665429815666348320222528858773782727263459586082977268686821437529396702002204423023354471207927807 rfl
  have hInt17 : (61202673340313234957702801138857583781767185877725157608808027812305147486531955945546532442839207120908946263471300994282128646514644677443946330122574598189282935912483 : Int) * 1099511627776 ≤ (1682396101495 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23859492141885423202655100879552856167348521864581861920484544862419582349720077271129137814803051154293903239612772694857527135962147412575732764848376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G010082F01AtanPositive.hi) = N3.frac (1682396101495) 1099511627776 := root129_rup_cert (1682396101495 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082F01AtanValue.lo = N3.frac (1682396101493) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082F01AtanValue.hi = N3.frac (1682396101495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682396101493 : Int) * 1099511627776 = (1682396101493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082F01AtanPositive.lo) = q11EdgeS002G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682396101495 : Int) * 1099511627776 = (1682396101495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082F01AtanPositive.hi) = q11EdgeS002G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082F01 : EV := ⟨⟨((1809188890329 : Rat) / 1099511627776), ((56537152823 : Rat) / 34359738368)⟩, ⟨((747827409745 : Rat) / 549755813888), ((2991309638983 : Rat) / 2199023255552)⟩, ⟨((1682396101493 : Rat) / 1099511627776), ((1682396101495 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082F01AtU_exact : edge q11EdgeS002G010082F01U q11EdgeS002G010082Y = q11EdgeS002G010082F01 := by
  refine q11Edge082_exact q11EdgeS002G010082F01U q11EdgeS002G010082Y q11EdgeS002G010082F01LogArgument q11EdgeS002G010082F01AtanArgument q11EdgeS002G010082F01LogValue q11EdgeS002G010082F01AtanValue q11EdgeS002G010082F01
    q11EdgeS002G010082F01LogArgument_exact q11EdgeS002G010082F01AtanArgument_exact q11EdgeS002G010082F01LogValue_exact q11EdgeS002G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F01U = N3.frac (31303395489269594021) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (31303395489269594021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31303395489269594021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082F01LogValue.lo = N3.frac (747827409745) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G010082F01LogValue.hi = N3.frac (2991309638983) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747827409745 : Int) * (549755813888 : Int) = (747827409745 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) = N3.frac (747827409745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2991309638983 : Int) * (2199023255552 : Int) = (2991309638983 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) = N3.frac (2991309638983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082F01AtanValue.lo = N3.frac (1682396101493) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082F01AtanValue.hi = N3.frac (1682396101495) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747827409745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198071595857 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (198071595857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31303395489269594021 : Int) * (198071595857 : Int) * (4419305048431521137699061760000 : Int) = (6200313500302443807045975570997 : Int) * 8038669054133645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (6200313500302443807045975570997) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1682396101493 : Int) * (13810328276348503555309568 : Int) = (3348193351826937580565625 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.lo) = N3.frac (3348193351826937580565625) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6200313500302443807045975570997 : Int) * 13810328276348503555309568 + (3348193351826937580565625 : Int) * 4419305048431521137699061760000) * (4419305048431521137699061760000 : Int) = (7271735372887063832826975570997 : Int) * 4419305048431521137699061760000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.lo)) = N3.frac (7271735372887063832826975570997) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2991309638983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792286383431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (792286383431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31303395489269594021 : Int) * (792286383431 : Int) * (17677220193726084550796247040000 : Int) = (24801254001303685414651711066051 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (24801254001303685414651711066051) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1682396101495 : Int) * (13810328276348503555309568 : Int) = (3348193351830917848171875 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.hi) = N3.frac (3348193351830917848171875) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((24801254001303685414651711066051 : Int) * 13810328276348503555309568 + (3348193351830917848171875 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (29086941491647260260311711066051 : Int) * 17677220193726084550796247040000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.hi)) = N3.frac (29086941491647260260311711066051) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4419305048431521137699061760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1809188890329 : Int) * 4419305048431521137699061760000 ≤ (7271735372887063832826975570997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2202562385532299911060806172672 rfl
  have hInt80 : (7271735372887063832826975570997 : Int) * 1099511627776 < ((1809188890329 : Int)+1) * 4419305048431521137699061760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216742662899221226638255587327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.lo))) = N3.frac (1809188890329) 1099511627776 := root129_rdn_cert (1809188890329 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1809188890336 : Int)-1) * 17677220193726084550796247040000 < (29086941491647260260311711066051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11603999026597800409398903832575 rfl
  have hInt84 : (29086941491647260260311711066051 : Int) * 1099511627776 ≤ (1809188890336 : Int) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6073221167128284141397343207424 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.hi))) = N3.frac (1809188890336) 1099511627776 := root129_rup_cert (1809188890336 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082F01.g.lo = N3.frac (1809188890329) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1809188890329 : Int) * 1099511627776 = (1809188890329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.lo))) = q11EdgeS002G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082F01.g.hi = N3.frac (56537152823) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1809188890336 : Int) * 34359738368 = (56537152823 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F01AtanValue.hi))) = q11EdgeS002G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082F01.l.lo = N3.frac (747827409745) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747827409745 : Int) * 549755813888 = (747827409745 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.lo) = q11EdgeS002G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082F01.l.hi = N3.frac (2991309638983) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2991309638983 : Int) * 2199023255552 = (2991309638983 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F01LogValue.hi) = q11EdgeS002G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082F01.a.lo = N3.frac (1682396101493) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682396101493 : Int) * 1099511627776 = (1682396101493 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082F01AtanValue.lo = q11EdgeS002G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082F01.a.hi = N3.frac (1682396101495) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682396101495 : Int) * 1099511627776 = (1682396101495 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082F01AtanValue.hi = q11EdgeS002G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082F01_exact : edge (q11EdgeS002G010082X + frequencyEdge 1) q11EdgeS002G010082Y = q11EdgeS002G010082F01 := by
  rw [q11EdgeS002G010082F01U_exact]
  exact q11EdgeS002G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
