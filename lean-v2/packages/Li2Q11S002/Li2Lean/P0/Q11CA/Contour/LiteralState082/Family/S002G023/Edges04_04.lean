/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P04U : Rat := ((8253516274307345954459 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082P04LogArgument : Rat := ((68950188221431768627547800267254313701982681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082P04AtanArgument : Rat := ((8253516274307345954459 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082P04U_exact : q11EdgeS002G023082X - pinnedEdge 4 = q11EdgeS002G023082P04U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (24 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (8253516274307345954459 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 4) = N3.frac (8253516274307345954459) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P04U = N3.frac (8253516274307345954459) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8253516274307345954459 : Int) * 5031641552646805205000 = (8253516274307345954459 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 4) = q11EdgeS002G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P04LogArgument_exact : q11EdgeS002G023082P04U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P04LogArgument := by
  have hBridge1 : q11EdgeS002G023082P04U = N3.frac (8253516274307345954459) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8253516274307345954459 : Int) * (8253516274307345954459 : Int) * (25317416714321952595474113293215092025000000 : Int) = (68120530890256212749845300267254313701982681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082P04U * q11EdgeS002G023082P04U) = N3.frac (68120530890256212749845300267254313701982681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04U ^ 2) = (q11EdgeS002G023082P04U * q11EdgeS002G023082P04U) := pow_two q11EdgeS002G023082P04U
  have hBridge8 : (q11EdgeS002G023082P04U ^ 2) = N3.frac (68120530890256212749845300267254313701982681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68120530890256212749845300267254313701982681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P04U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P04LogArgument = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 = (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P04U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P04AtanArgument_exact : q11EdgeS002G023082P04U / q11EdgeS002G023082Y = q11EdgeS002G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P04U = N3.frac (8253516274307345954459) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8253516274307345954459 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (8253516274307345954459 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P04U / q11EdgeS002G023082Y) = N3.frac (8253516274307345954459) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P04AtanArgument = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8253516274307345954459 : Int) * 910855274550000000000 = (8253516274307345954459 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P04U / q11EdgeS002G023082Y) = q11EdgeS002G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P04LogK : Int := 2
def q11EdgeS002G023082P04LogDown : Rat := ((374305238871 : Rat) / 549755813888)
def q11EdgeS002G023082P04LogUp : Rat := ((748610477743 : Rat) / 1099511627776)
def q11EdgeS002G023082P04LogY : Rat := ((-175450575017 : Rat) / 924061052759)
theorem q11EdgeS002G023082P04LogK_exact : logRed q11EdgeS002G023082P04LogArgument = q11EdgeS002G023082P04LogK := by
  have hBridge1 : q11EdgeS002G023082P04LogArgument = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1527103034657972577828823329225361445127721 : Int) * 68950188221431768627547800267254313701982681 + (-4158956771194687847329854005115646277343879 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P04LogArgument.num = (68950188221431768627547800267254313701982681 : Int) ∧ q11EdgeS002G023082P04LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (1527103034657972577828823329225361445127721) (-4158956771194687847329854005115646277343879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68950188221431768627547800267254313701982681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68950188221431768627547800267254313701982681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68950188221431768627547800267254313701982681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50634833428643905190948226586430184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68950188221431768627547800267254313701982681 : Int) * 1 * (50634833428643905190948226586430184050000000 : Int) = (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P04LogArgument / pow2z (1 : Int)) = N3.frac (68950188221431768627547800267254313701982681) (50634833428643905190948226586430184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50634833428643905190948226586430184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50634833428643905190948226586430184049999999 rfl
  have hInt41 : (4 : Int) * 50634833428643905190948226586430184050000000 < (68950188221431768627547800267254313701982681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4311230949719685118850494456042204905948042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68950188221431768627547800267254313701982681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G023082P04LogDown_exact : rdn (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK) = q11EdgeS002G023082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogArgument = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68950188221431768627547800267254313701982681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK) = N3.frac (68950188221431768627547800267254313701982681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748610477742 : Int) * 101269666857287810381896453172860368100000000 ≤ (68950188221431768627547800267254313701982681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614788609080069386586416625741314670547456 rfl
  have hInt18 : (68950188221431768627547800267254313701982681 : Int) * 1099511627776 < ((748610477742 : Int)+1) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100654878248207740995310036547119053429452543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK)) = N3.frac (748610477742) 1099511627776 := root129_rdn_cert (748610477742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P04LogDown = N3.frac (374305238871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748610477742 : Int) * 549755813888 = (374305238871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK)) = q11EdgeS002G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P04LogUp_exact : rup (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK) = q11EdgeS002G023082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogArgument = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68950188221431768627547800267254313701982681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (68950188221431768627547800267254313701982681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK) = N3.frac (68950188221431768627547800267254313701982681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748610477743 : Int)-1) * 101269666857287810381896453172860368100000000 < (68950188221431768627547800267254313701982681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614788609080069386586416625741314670547455 rfl
  have hInt18 : (68950188221431768627547800267254313701982681 : Int) * 1099511627776 ≤ (748610477743 : Int) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100654878248207740995310036547119053429452544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK)) = N3.frac (748610477743) 1099511627776 := root129_rup_cert (748610477743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P04LogUp = N3.frac (748610477743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748610477743 : Int) * 1099511627776 = (748610477743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P04LogArgument / pow2z q11EdgeS002G023082P04LogK)) = q11EdgeS002G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P04LogY_exact : logCoordinate q11EdgeS002G023082P04LogDown = q11EdgeS002G023082P04LogY := by
  have hBridge1 : q11EdgeS002G023082P04LogDown = N3.frac (374305238871) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374305238871 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175450575017 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P04LogDown - (1 : Rat)) = N3.frac (-175450575017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374305238871 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924061052759 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P04LogDown + (1 : Rat)) = N3.frac (924061052759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175450575017 : Int) * 549755813888 * (924061052759 : Int) = (-175450575017 : Int) * 549755813888 * (924061052759 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P04LogDown - (1 : Rat)) / (q11EdgeS002G023082P04LogDown + (1 : Rat))) = N3.frac (-175450575017) (924061052759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P04LogDown = ((q11EdgeS002G023082P04LogDown - (1 : Rat)) / (q11EdgeS002G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P04LogDown = N3.frac (-175450575017) (924061052759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt23 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175450575017 : Int) * 924061052759 = (-175450575017 : Int) * 924061052759 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P04LogDown = q11EdgeS002G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P04LogH0 : Rat := ((1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508 : Rat) / 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465)
def q11EdgeS002G023082P04LogH1 : Rat := ((627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187 : Rat) / 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265)
def q11EdgeS002G023082P04LogH2 : Rat := ((442887505132079590014471250607594167536715736535225782632516868544745077088 : Rat) / 2157283566171508885901486728547278169091637783379921432749200206711033083065)
def q11EdgeS002G023082P04LogH3 : Rat := ((74267143841319187096468079358007150392855441755855 : Rat) / 505284409945210130588869679688579663126174622738773)
def q11EdgeS002G023082P04LogH4 : Rat := ((9669823259950948697585492 : Rat) / 84534994093381066769696019)
def q11EdgeS002G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P04LogP1 : Rat := ((30782904273795944550289 : Rat) / 853888829226071381512081)
def q11EdgeS002G023082P04LogP2 : Rat := ((947587195529684628325958170696928758449983521 : Rat) / 729126132677070895510634458425078878969948950561)
def q11EdgeS002G023082P04LogP3 : Rat := ((29169485931065042307843044152208652553546974643728428475321805787569 : Rat) / 622592659789757254228423298282042761642608306891752217243636423293227441)
def q11EdgeS002G023082P04LogP4 : Rat := ((897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441 : Rat) / 531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721)
def q11EdgeS002G023082P04LogP5 : Rat := ((27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449 : Rat) / 453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401)
def q11EdgeS002G023082P04LogP6 : Rat := ((850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761 : Rat) / 387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481)
theorem q11EdgeS002G023082P04LogH6_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 6 0 = q11EdgeS002G023082P04LogH6 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P04LogH5_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 5 1 = q11EdgeS002G023082P04LogH5 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 853888829226071381512081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH6)) = q11EdgeS002G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 5 0 q11EdgeS002G023082P04LogH6 q11EdgeS002G023082P04LogH5 q11EdgeS002G023082P04LogH6_exact hBridge32
theorem q11EdgeS002G023082P04LogH4_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 4 2 = q11EdgeS002G023082P04LogH4 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH4 = N3.frac (9669823259950948697585492) (84534994093381066769696019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9392777121486785196632891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (1 : Int) * (9392777121486785196632891 : Int) = (30782904273795944550289 : Int) * 853888829226071381512081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH5) = N3.frac (30782904273795944550289) (9392777121486785196632891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9392777121486785196632891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84534994093381066769696019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9392777121486785196632891 + (30782904273795944550289 : Int) * 9) * (84534994093381066769696019 : Int) = (9669823259950948697585492 : Int) * 9 * 9392777121486785196632891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH5)) = N3.frac (9669823259950948697585492) (84534994093381066769696019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84534994093381066769696019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84534994093381066769696019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9669823259950948697585492 : Int) * 84534994093381066769696019 = (9669823259950948697585492 : Int) * 84534994093381066769696019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH5)) = q11EdgeS002G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 4 1 q11EdgeS002G023082P04LogH5 q11EdgeS002G023082P04LogH4 q11EdgeS002G023082P04LogH5_exact hBridge32
theorem q11EdgeS002G023082P04LogH3_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 3 3 = q11EdgeS002G023082P04LogH3 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH3 = N3.frac (74267143841319187096468079358007150392855441755855) (505284409945210130588869679688579663126174622738773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH4 = N3.frac (9669823259950948697585492) (84534994093381066769696019) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84534994093381066769696019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72183487135030018655552811384082809018024946105539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (9669823259950948697585492 : Int) * (72183487135030018655552811384082809018024946105539 : Int) = (297665243755595491559323996274905910690070807188 : Int) * 853888829226071381512081 * 84534994093381066769696019 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH4) = N3.frac (297665243755595491559323996274905910690070807188) (72183487135030018655552811384082809018024946105539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72183487135030018655552811384082809018024946105539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505284409945210130588869679688579663126174622738773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72183487135030018655552811384082809018024946105539 + (297665243755595491559323996274905910690070807188 : Int) * 7) * (505284409945210130588869679688579663126174622738773 : Int) = (74267143841319187096468079358007150392855441755855 : Int) * 7 * 72183487135030018655552811384082809018024946105539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH4)) = N3.frac (74267143841319187096468079358007150392855441755855) (505284409945210130588869679688579663126174622738773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505284409945210130588869679688579663126174622738773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505284409945210130588869679688579663126174622738773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74267143841319187096468079358007150392855441755855 : Int) * 505284409945210130588869679688579663126174622738773 = (74267143841319187096468079358007150392855441755855 : Int) * 505284409945210130588869679688579663126174622738773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH4)) = q11EdgeS002G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 3 2 q11EdgeS002G023082P04LogH4 q11EdgeS002G023082P04LogH3 q11EdgeS002G023082P04LogH4_exact hBridge32
theorem q11EdgeS002G023082P04LogH2_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 2 4 = q11EdgeS002G023082P04LogH2 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH2 = N3.frac (442887505132079590014471250607594167536715736535225782632516868544745077088) (2157283566171508885901486728547278169091637783379921432749200206711033083065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH3 = N3.frac (74267143841319187096468079358007150392855441755855) (505284409945210130588869679688579663126174622738773) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505284409945210130588869679688579663126174622738773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (431456713234301777180297345709455633818327556675984286549840041342206616613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (74267143841319187096468079358007150392855441755855 : Int) * (431456713234301777180297345709455633818327556675984286549840041342206616613 : Int) = (2286158379555562566834780979627706743677635971848299216535365440507692095 : Int) * 853888829226071381512081 * 505284409945210130588869679688579663126174622738773 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH3) = N3.frac (2286158379555562566834780979627706743677635971848299216535365440507692095) (431456713234301777180297345709455633818327556675984286549840041342206616613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (431456713234301777180297345709455633818327556675984286549840041342206616613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2157283566171508885901486728547278169091637783379921432749200206711033083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 431456713234301777180297345709455633818327556675984286549840041342206616613 + (2286158379555562566834780979627706743677635971848299216535365440507692095 : Int) * 5) * (2157283566171508885901486728547278169091637783379921432749200206711033083065 : Int) = (442887505132079590014471250607594167536715736535225782632516868544745077088 : Int) * 5 * 431456713234301777180297345709455633818327556675984286549840041342206616613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH3)) = N3.frac (442887505132079590014471250607594167536715736535225782632516868544745077088) (2157283566171508885901486728547278169091637783379921432749200206711033083065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2157283566171508885901486728547278169091637783379921432749200206711033083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2157283566171508885901486728547278169091637783379921432749200206711033083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (442887505132079590014471250607594167536715736535225782632516868544745077088 : Int) * 2157283566171508885901486728547278169091637783379921432749200206711033083065 = (442887505132079590014471250607594167536715736535225782632516868544745077088 : Int) * 2157283566171508885901486728547278169091637783379921432749200206711033083065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH3)) = q11EdgeS002G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 2 3 q11EdgeS002G023082P04LogH3 q11EdgeS002G023082P04LogH2 q11EdgeS002G023082P04LogH3_exact hBridge32
theorem q11EdgeS002G023082P04LogH1_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 1 5 = q11EdgeS002G023082P04LogH1 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH1 = N3.frac (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187) (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH2 = N3.frac (442887505132079590014471250607594167536715736535225782632516868544745077088) (2157283566171508885901486728547278169091637783379921432749200206711033083065) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2157283566171508885901486728547278169091637783379921432749200206711033083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (442887505132079590014471250607594167536715736535225782632516868544745077088 : Int) * (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) = (13633363674541116136933525460985588160682825688264774489030832394035129230669963247280954797678432 : Int) * 853888829226071381512081 * 2157283566171508885901486728547278169091637783379921432749200206711033083065 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH2) = N3.frac (13633363674541116136933525460985588160682825688264774489030832394035129230669963247280954797678432) (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 + (13633363674541116136933525460985588160682825688264774489030832394035129230669963247280954797678432 : Int) * 3) * (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) = (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187 : Int) * 3 * 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH2)) = N3.frac (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187) (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187 : Int) * 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 = (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187 : Int) * 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH2)) = q11EdgeS002G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 1 4 q11EdgeS002G023082P04LogH2 q11EdgeS002G023082P04LogH1 q11EdgeS002G023082P04LogH2_exact hBridge32
theorem q11EdgeS002G023082P04LogH0_exact : hsum (q11EdgeS002G023082P04LogY ^ 2) 0 6 = q11EdgeS002G023082P04LogH0 := by
  have hBridge1 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt2 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge6 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge8 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P04LogH0 = N3.frac (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508) (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P04LogH1 = N3.frac (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187) (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265) := rfl
  have hInt19 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30782904273795944550289 : Int) * (627660143216819053424672503639808655967381860842049306378800655367077077650311459568275886455681187 : Int) * (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) = (19321202105120393875561206871218661549927397249049378242885329764741236223841452067311924007906305792964062039515872713043 : Int) * 853888829226071381512081 * 1842080338626833811863216934536469203420097105461353595669309468919125845258924488962984794974008265 := rfl
  have hBridge23 : ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH1) = N3.frac (19321202105120393875561206871218661549927397249049378242885329764741236223841452067311924007906305792964062039515872713043) (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 + (19321202105120393875561206871218661549927397249049378242885329764741236223841452067311924007906305792964062039515872713043 : Int) * 1) * (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) = (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508 : Int) * 1 * 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH1)) = N3.frac (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508) (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508 : Int) * 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 = (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508 : Int) * 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P04LogY ^ 2) * q11EdgeS002G023082P04LogH1)) = q11EdgeS002G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 0 5 q11EdgeS002G023082P04LogH1 q11EdgeS002G023082P04LogH0 q11EdgeS002G023082P04LogH1_exact hBridge32
theorem q11EdgeS002G023082P04LogP0_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P04LogP0 := by
  have hBridge1 : q11EdgeS002G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P04LogP1_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P04LogP1 := by
  have hBridge1 : q11EdgeS002G023082P04LogP1 = N3.frac (30782904273795944550289) (853888829226071381512081) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30782904273795944550289 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 1 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP0 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30782904273795944550289 : Int) * 853888829226071381512081 = (30782904273795944550289 : Int) * 853888829226071381512081 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP0 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 0 q11EdgeS002G023082P04LogP0 q11EdgeS002G023082P04LogP1 q11EdgeS002G023082P04LogP0_exact hBridge19
theorem q11EdgeS002G023082P04LogP2_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P04LogP2 := by
  have hBridge1 : q11EdgeS002G023082P04LogP2 = N3.frac (947587195529684628325958170696928758449983521) (729126132677070895510634458425078878969948950561) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP1 = N3.frac (30782904273795944550289) (853888829226071381512081) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729126132677070895510634458425078878969948950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30782904273795944550289 : Int) * (30782904273795944550289 : Int) * (729126132677070895510634458425078878969948950561 : Int) = (947587195529684628325958170696928758449983521 : Int) * 853888829226071381512081 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP1 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (947587195529684628325958170696928758449983521) (729126132677070895510634458425078878969948950561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729126132677070895510634458425078878969948950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729126132677070895510634458425078878969948950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (947587195529684628325958170696928758449983521 : Int) * 729126132677070895510634458425078878969948950561 = (947587195529684628325958170696928758449983521 : Int) * 729126132677070895510634458425078878969948950561 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP1 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 1 q11EdgeS002G023082P04LogP1 q11EdgeS002G023082P04LogP2 q11EdgeS002G023082P04LogP1_exact hBridge19
theorem q11EdgeS002G023082P04LogP3_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P04LogP3 := by
  have hBridge1 : q11EdgeS002G023082P04LogP3 = N3.frac (29169485931065042307843044152208652553546974643728428475321805787569) (622592659789757254228423298282042761642608306891752217243636423293227441) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP2 = N3.frac (947587195529684628325958170696928758449983521) (729126132677070895510634458425078878969948950561) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (729126132677070895510634458425078878969948950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622592659789757254228423298282042761642608306891752217243636423293227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (947587195529684628325958170696928758449983521 : Int) * (30782904273795944550289 : Int) * (622592659789757254228423298282042761642608306891752217243636423293227441 : Int) = (29169485931065042307843044152208652553546974643728428475321805787569 : Int) * 729126132677070895510634458425078878969948950561 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP2 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (29169485931065042307843044152208652553546974643728428475321805787569) (622592659789757254228423298282042761642608306891752217243636423293227441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622592659789757254228423298282042761642608306891752217243636423293227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622592659789757254228423298282042761642608306891752217243636423293227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29169485931065042307843044152208652553546974643728428475321805787569 : Int) * 622592659789757254228423298282042761642608306891752217243636423293227441 = (29169485931065042307843044152208652553546974643728428475321805787569 : Int) * 622592659789757254228423298282042761642608306891752217243636423293227441 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP2 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 2 q11EdgeS002G023082P04LogP2 q11EdgeS002G023082P04LogP3 q11EdgeS002G023082P04LogP2_exact hBridge19
theorem q11EdgeS002G023082P04LogP4_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P04LogP4 := by
  have hBridge1 : q11EdgeS002G023082P04LogP4 = N3.frac (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441) (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP3 = N3.frac (29169485931065042307843044152208652553546974643728428475321805787569) (622592659789757254228423298282042761642608306891752217243636423293227441) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (622592659789757254228423298282042761642608306891752217243636423293227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29169485931065042307843044152208652553546974643728428475321805787569 : Int) * (30782904273795944550289 : Int) * (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 : Int) = (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441 : Int) * 622592659789757254228423298282042761642608306891752217243636423293227441 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP3 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441) (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441 : Int) * 531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 = (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441 : Int) * 531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP3 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 3 q11EdgeS002G023082P04LogP3 q11EdgeS002G023082P04LogP4 q11EdgeS002G023082P04LogP3_exact hBridge19
theorem q11EdgeS002G023082P04LogP5_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P04LogP5 := by
  have hBridge1 : q11EdgeS002G023082P04LogP5 = N3.frac (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449) (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP4 = N3.frac (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441) (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897921493131812767660590302800876283553480014289478091789197400425268617024479005171557441 : Int) * (30782904273795944550289 : Int) * (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 : Int) = (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449 : Int) * 531624917352621590725315132622357634464674489310635958346121058851118570060295667810385222214721 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP4 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449) (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449 : Int) * 453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 = (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449 : Int) * 453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP4 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 4 q11EdgeS002G023082P04LogP4 q11EdgeS002G023082P04LogP5 q11EdgeS002G023082P04LogP4_exact hBridge19
theorem q11EdgeS002G023082P04LogP6_exact : (q11EdgeS002G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P04LogP6 := by
  have hBridge1 : q11EdgeS002G023082P04LogP6 = N3.frac (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761) (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481) := rfl
  have hBridge2 : q11EdgeS002G023082P04LogP5 = N3.frac (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449) (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401) := rfl
  have hBridge3 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hInt4 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge8 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge10 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge9.trans hBridge8
  have hInt11 : (453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27640631368460515116900769561346415408293897366519776507532158806425163916445373600623898559699642785670476650449 : Int) * (30782904273795944550289 : Int) * (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 : Int) = (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761 : Int) * 453948578265637009696709645539421260204595581871343633045692273886867557082434993646198774801090200447792729976637544401 * 853888829226071381512081 := rfl
  have hBridge15 : (q11EdgeS002G023082P04LogP5 * (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761) (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761 : Int) * 387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 = (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761 : Int) * 387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 := rfl
  have hBridge19 : (q11EdgeS002G023082P04LogP5 * (q11EdgeS002G023082P04LogY ^ 2)) = q11EdgeS002G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04LogY ^ 2) 5 q11EdgeS002G023082P04LogP5 q11EdgeS002G023082P04LogP6 q11EdgeS002G023082P04LogP5_exact hBridge19
def q11EdgeS002G023082P04LogPositive : QI := ⟨((550795823625 : Rat) / 549755813888), ((550795824577 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P04LogPositive_exact : logPos q11EdgeS002G023082P04LogArgument q11EdgeS002G023082P04LogK = q11EdgeS002G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P04LogArgument q11EdgeS002G023082P04LogK q11EdgeS002G023082P04LogDown q11EdgeS002G023082P04LogUp q11EdgeS002G023082P04LogY q11EdgeS002G023082P04LogH0 q11EdgeS002G023082P04LogP6 q11EdgeS002G023082P04LogPositive
    q11EdgeS002G023082P04LogDown_exact q11EdgeS002G023082P04LogUp_exact q11EdgeS002G023082P04LogY_exact q11EdgeS002G023082P04LogH0_exact q11EdgeS002G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04LogDown = N3.frac (374305238871) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P04LogUp = N3.frac (748610477743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P04LogY = N3.frac (-175450575017) (924061052759) := rfl
  have hBridge7 : q11EdgeS002G023082P04LogH0 = N3.frac (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508) (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465) := rfl
  have hBridge8 : q11EdgeS002G023082P04LogP6 = N3.frac (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761) (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374305238871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374305238870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924061052759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924061052758 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175450575017 : Int) * 1 < (0 : Int) * 924061052759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175450575016 rfl
  have hBridge16 : q11EdgeS002G023082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082P04LogY) = N3.frac (175450575017) (924061052759) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175450575017) (924061052759))
  have hInt18 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175450575017 : Int) * (1592253025795552632474660128665313328158851088433255066746209058782737321514478705051390678693683850344565871408564964062508 : Int) * (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) = (-279361708948387843248967187255972428167944441383690919085651094568325617132981694092268037112320721948960655719866402683566968931162636 : Int) * 924061052759 * 1572931823690432238599098921794094666608923691184205688503323729017996085290637252984078754685777544551601809369049091349465 := rfl
  have hBridge22 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0) = N3.frac (-279361708948387843248967187255972428167944441383690919085651094568325617132981694092268037112320721948960655719866402683566968931162636) (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-279361708948387843248967187255972428167944441383690919085651094568325617132981694092268037112320721948960655719866402683566968931162636 : Int) * (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) = (-558723417896775686497934374511944856335888882767381838171302189136651234265963388184536074224641443897921311439732805367133937862325272 : Int) * 1 * 1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) = N3.frac (-558723417896775686497934374511944856335888882767381838171302189136651234265963388184536074224641443897921311439732805367133937862325272) (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358186042271604523500850621240215003608989912596848325098018249070939750516109577596697415987039849745981579744029975710913573643215096057872868822537049079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175450575017 : Int) * (850858909482601438128099125209933775797147145293161741852854412924532229340657114078935025301279861132515425849007680219462904354929761 : Int) * (358186042271604523500850621240215003608989912596848325098018249070939750516109577596697415987039849745981579744029975710913573643215096057872868822537049079 : Int) = (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 924061052759 * 387621620024084419372942629916352699499424648055380887564974608852061024207516604891158547470790395584870586554180621949090092787349418155408481 := rfl
  have hBridge32 : ((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) = N3.frac (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937) (358186042271604523500850621240215003608989912596848325098018249070939750516109577596697415987039849745981579744029975710913573643215096057872868822537049079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924061052759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175450575017 : Int) * (-175450575017 : Int) * (853888829226071381512081 : Int) = (30782904273795944550289 : Int) * 924061052759 * 924061052759 := rfl
  have hBridge37 : (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) = N3.frac (30782904273795944550289) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082P04LogY ^ 2) = (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogY) := pow_two q11EdgeS002G023082P04LogY
  have hBridge39 : (q11EdgeS002G023082P04LogY ^ 2) = N3.frac (30782904273795944550289) (853888829226071381512081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 853888829226071381512081 - (30782904273795944550289 : Int) * 1) * (853888829226071381512081 : Int) = (823105924952275436961792 : Int) * 1 * 853888829226071381512081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2)) = N3.frac (823105924952275436961792) (853888829226071381512081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (358186042271604523500850621240215003608989912596848325098018249070939750516109577596697415987039849745981579744029975710913573643215096057872868822537049079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (853888829226071381512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (345273346527065817543188891599761044891731112254772813931747647812345923363905285885739040599376337033015181844569121431918612222377465079978566541354467328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (823105924952275436961792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 853888829226071381512081 * (345273346527065817543188891599761044891731112254772813931747647812345923363905285885739040599376337033015181844569121431918612222377465079978566541354467328 : Int) = (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 358186042271604523500850621240215003608989912596848325098018249070939750516109577596697415987039849745981579744029975710913573643215096057872868822537049079 * (823105924952275436961792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))) = N3.frac (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937) (345273346527065817543188891599761044891731112254772813931747647812345923363905285885739040599376337033015181844569121431918612222377465079978566541354467328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (345273346527065817543188891599761044891731112254772813931747647812345923363905285885739040599376337033015181844569121431918612222377465079978566541354467328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * (172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 : Int) = (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 1 * 345273346527065817543188891599761044891731112254772813931747647812345923363905285885739040599376337033015181844569121431918612222377465079978566541354467328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2)))) = N3.frac (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937) (172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G023082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((748610477743 : Int) * 549755813888 - (374305238871 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748610477742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374305238871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (748610477742 : Int) = (1 : Int) * 1099511627776 * (374305238871 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) / q11EdgeS002G023082P04LogDown) = N3.frac (1) (748610477742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-558723417896775686497934374511944856335888882767381838171302189136651234265963388184536074224641443897921311439732805367133937862325272 : Int) * 172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 - (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935) * (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) = (-76648092785826368586430036070115403042757474953298488359050760827910928820462773912166749778023938048930565500865366885669801145367552420192581318824676650139 : Int) * 1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 * 172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) = N3.frac (-76648092785826368586430036070115403042757474953298488359050760827910928820462773912166749778023938048930565500865366885669801145367552420192581318824676650139) (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-76648092785826368586430036070115403042757474953298488359050760827910928820462773912166749778023938048930565500865366885669801145367552420192581318824676650139 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) * (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Int) = (19051796638050541786786204730723533997038409913812815814199041834502032233521022014925947650856230442486692225113280955500814616012001198103867063162695736435477692533613653 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogK : Rat) * L2.lo)) = N3.frac (19051796638050541786786204730723533997038409913812815814199041834502032233521022014925947650856230442486692225113280955500814616012001198103867063162695736435477692533613653) (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-558723417896775686497934374511944856335888882767381838171302189136651234265963388184536074224641443897921311439732805367133937862325272 : Int) * 172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 + (149283684927059976276606139623257561804099424189845272646068621750395136263567209441780916516090995301741740300831022913354023323973300026096380937 : Int) * 1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935) * (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) = (-76648092440981056404921490871155220513032507185828818480508181015492412577050009143326495967510020896760366353841946790750138215519758541814258258542036685669 : Int) * 1453485036917514590915636425021832926655949150619573315911577748106955099830207014478451628320705302062835192565332732903138987871423935 * 172636673263532908771594445799880522445865556127386406965873823906172961681952642942869520299688168516507590922284560715959306111188732539989283270677233664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) = N3.frac (-76648092440981056404921490871155220513032507185828818480508181015492412577050009143326495967510020896760366353841946790750138215519758541814258258542036685669) (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748610477742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-76648092440981056404921490871155220513032507185828818480508181015492412577050009143326495967510020896760366353841946790750138215519758541814258258542036685669 : Int) * 748610477742 + (1 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) * (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) = (-76648092440714702455106618217604906821704715036241052368689512406241660455199099359266286718225978305171870282502696508548283647789527711365178516514233815909 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 * 748610477742 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) / q11EdgeS002G023082P04LogDown)) = N3.frac (-76648092440714702455106618217604906821704715036241052368689512406241660455199099359266286718225978305171870282502696508548283647789527711365178516514233815909) (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-76648092440714702455106618217604906821704715036241052368689512406241660455199099359266286718225978305171870282502696508548283647789527711365178516514233815909 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920) * (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Int) = (19051796670962955014985420483110509975919782659980490832243627811705738113243125428138125175545263030392263572374228187403380575237512943945968045774093365829758626329090987 : Int) * 199395357619380509631191584898862003424974717327131300045584266611629770742655302599014295946139834636566267515238667626932998558422986083687622177632204881920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) / q11EdgeS002G023082P04LogDown)) + ((q11EdgeS002G023082P04LogK : Rat) * L2.hi)) = N3.frac (19051796670962955014985420483110509975919782659980490832243627811705738113243125428138125175545263030392263572374228187403380575237512943945968045774093365829758626329090987) (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101591647250 : Int) * 19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 ≤ (19051796638050541786786204730723533997038409913812815814199041834502032233521022014925947650856230442486692225113280955500814616012001198103867063162695736435477692533613653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10755566680387024081206343728849350679173852541117229028536774767337399418597799946739686741815551142986976469445258013051565563077032609899099616515149713769989205527625728 rfl
  have hInt115 : (19051796638050541786786204730723533997038409913812815814199041834502032233521022014925947650856230442486692225113280955500814616012001198103867063162695736435477692533613653 : Int) * 1099511627776 < ((1101591647250 : Int)+1) * 19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8260256456837221908706794174255622486812658434446897944194268725135227338323520262669483022335052593562998688792072197341672367070423185740665376926642286230010794472374271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogK : Rat) * L2.lo))) = N3.frac (1101591647250) 1099511627776 := root129_rdn_cert (1101591647250 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101591649154 : Int)-1) * 19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 < (19051796670962955014985420483110509975919782659980490832243627811705738113243125428138125175545263030392263572374228187403380575237512943945968045774093365829758626329090987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11225179116321562390129430122154563551067090966156500260591289144720675384852296477410274505981203094573700328637522893969048429924704770253195842478388136276562578780454911 rfl
  have hInt119 : (19051796670962955014985420483110509975919782659980490832243627811705738113243125428138125175545263030392263572374228187403380575237512943945968045774093365829758626329090987 : Int) * 1099511627776 ≤ (1101591649154 : Int) * 19015823137224245989913137903104973165986510975564126972731043492472626756921320209409169764150603736549975158237330210393237930147455795639764993441792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7790644020902683599783707780950409614919420009407626712139754347751951372069023731998895258169400641976274829599807316424189500222751025386569150963403863723437421219545088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) / q11EdgeS002G023082P04LogDown)) + ((q11EdgeS002G023082P04LogK : Rat) * L2.hi))) = N3.frac (1101591649154) 1099511627776 := root129_rup_cert (1101591649154 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082P04LogPositive.lo = N3.frac (550795823625) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G023082P04LogPositive.hi = N3.frac (550795824577) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101591647250 : Int) * 549755813888 = (550795823625 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogK : Rat) * L2.lo))) = q11EdgeS002G023082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101591649154 : Int) * 549755813888 = (550795824577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082P04LogY * q11EdgeS002G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P04LogY) * q11EdgeS002G023082P04LogP6) / ((1 : Rat) - (q11EdgeS002G023082P04LogY ^ 2))))) + ((q11EdgeS002G023082P04LogUp - q11EdgeS002G023082P04LogDown) / q11EdgeS002G023082P04LogDown)) + ((q11EdgeS002G023082P04LogK : Rat) * L2.hi))) = q11EdgeS002G023082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082P04LogValue : QI := ⟨((550795823625 : Rat) / 549755813888), ((550795824577 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P04LogValue_exact : logI q11EdgeS002G023082P04LogArgument = q11EdgeS002G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P04LogArgument q11EdgeS002G023082P04LogK q11EdgeS002G023082P04LogPositive q11EdgeS002G023082P04LogValue q11EdgeS002G023082P04LogK_exact q11EdgeS002G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04LogArgument = N3.frac (68950188221431768627547800267254313701982681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (68950188221431768627547800267254313701982681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68950188221431768627547800267254313701982680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P04LogPositive.lo = N3.frac (550795823625) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082P04LogPositive.hi = N3.frac (550795824577) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082P04LogValue.lo = N3.frac (550795823625) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082P04LogValue.hi = N3.frac (550795824577) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (550795823625 : Int) * 549755813888 = (550795823625 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082P04LogPositive.lo = q11EdgeS002G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (550795824577 : Int) * 549755813888 = (550795824577 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082P04LogPositive.hi = q11EdgeS002G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P04AtanMagnitude : Rat := ((8253516274307345954459 : Rat) / 910855274550000000000)
def q11EdgeS002G023082P04AtanReduced : Rat := ((910855274550000000000 : Rat) / 8253516274307345954459)
def q11EdgeS002G023082P04AtanRatio : Rat := ((910855274550000000000 : Rat) / 8253516274307345954459)
def q11EdgeS002G023082P04AtanDown : Rat := ((121341732699 : Rat) / 1099511627776)
def q11EdgeS002G023082P04AtanUp : Rat := ((30335433175 : Rat) / 274877906944)
def q11EdgeS002G023082P04AtanIndex : Nat := 0
theorem q11EdgeS002G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P04AtanArgument = q11EdgeS002G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P04AtanArgument = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (8253516274307345954459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8253516274307345954459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P04AtanMagnitude = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8253516274307345954459 : Int) * 910855274550000000000 = (8253516274307345954459 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P04AtanArgument = q11EdgeS002G023082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P04AtanMagnitude = q11EdgeS002G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P04AtanMagnitude = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (8253516274307345954459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7342660999757345954458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (8253516274307345954459 : Int) = (910855274550000000000 : Int) * 1 * (8253516274307345954459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P04AtanMagnitude) = N3.frac (910855274550000000000) (8253516274307345954459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P04AtanReduced = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hInt14 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 8253516274307345954459 = (910855274550000000000 : Int) * 8253516274307345954459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P04AtanMagnitude) = q11EdgeS002G023082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P04AtanIndex_exact : atIdx q11EdgeS002G023082P04AtanReduced = q11EdgeS002G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P04AtanReduced = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8253516274307345954459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8253516274307345954458 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 8253516274307345954459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966674077907345954458 rfl
  have hBridge13 : q11EdgeS002G023082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P04AtanIndex]
theorem q11EdgeS002G023082P04AtanRatio_exact : (q11EdgeS002G023082P04AtanReduced - (q11EdgeS002G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P04AtanReduced * ((q11EdgeS002G023082P04AtanIndex : Rat) / 4)) = q11EdgeS002G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P04AtanReduced = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 8253516274307345954459) * (8253516274307345954459 : Int) = (910855274550000000000 : Int) * 8253516274307345954459 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P04AtanReduced - ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (8253516274307345954459) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8253516274307345954459 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P04AtanReduced * ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P04AtanReduced * ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (8253516274307345954459 : Int) = (910855274550000000000 : Int) * 8253516274307345954459 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P04AtanReduced - ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P04AtanReduced * ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (8253516274307345954459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P04AtanRatio = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hInt35 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8253516274307345954459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 8253516274307345954459 = (910855274550000000000 : Int) * 8253516274307345954459 := rfl
  have hBridge38 : ((q11EdgeS002G023082P04AtanReduced - ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P04AtanReduced * ((q11EdgeS002G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P04AtanDown_exact : rdn q11EdgeS002G023082P04AtanRatio = q11EdgeS002G023082P04AtanDown := by
  have hBridge1 : q11EdgeS002G023082P04AtanRatio = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hInt2 : 0 < (8253516274307345954459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121341732699 : Int) * 8253516274307345954459 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4977551722716994845159 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((121341732699 : Int)+1) * 8253516274307345954459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3275964551590351109299 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P04AtanRatio) = N3.frac (121341732699) 1099511627776 := root129_rdn_cert (121341732699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121341732699 : Int) * 1099511627776 = (121341732699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P04AtanRatio) = q11EdgeS002G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P04AtanUp_exact : rup q11EdgeS002G023082P04AtanRatio = q11EdgeS002G023082P04AtanUp := by
  have hBridge1 : q11EdgeS002G023082P04AtanRatio = N3.frac (910855274550000000000) (8253516274307345954459) := rfl
  have hInt2 : 0 < (8253516274307345954459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121341732700 : Int)-1) * 8253516274307345954459 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4977551722716994845158 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (121341732700 : Int) * 8253516274307345954459 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3275964551590351109300 rfl
  have hBridge5 : (rup q11EdgeS002G023082P04AtanRatio) = N3.frac (121341732700) 1099511627776 := root129_rup_cert (121341732700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P04AtanUp = N3.frac (30335433175) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121341732700 : Int) * 274877906944 = (30335433175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P04AtanRatio) = q11EdgeS002G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P04AtanH0 : Rat := ((90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G023082P04AtanH1 : Rat := ((74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G023082P04AtanH2 : Rat := ((12261344105828999574022694643991533939441047949761910794227492256759058607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G023082P04AtanH3 : Rat := ((1447795149523242091229496912782275794026143516965 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G023082P04AtanH4 : Rat := ((1196879060991941893576957 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P04AtanP1 : Rat := ((14723816094395565824601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082P04AtanP2 : Rat := ((216790760381581893745149642178580269096809201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082P04AtanP3 : Rat := ((3191987286822588084200050479159432670550960351975828703091528953801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082P04AtanP4 : Rat := ((46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082P04AtanP5 : Rat := ((691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082P04AtanP6 : Rat := ((10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082P04AtanH6_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 6 0 = q11EdgeS002G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P04AtanH5_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 5 1 = q11EdgeS002G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14723816094395565824601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH6)) = q11EdgeS002G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 5 0 q11EdgeS002G023082P04AtanH6 q11EdgeS002G023082P04AtanH5 q11EdgeS002G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c66e79b50212308d : q11EdgeS002G023082P04AtanH4 = N3.frac (1196879060991941893576957) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanH4_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 4 2 = q11EdgeS002G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH4 = N3.frac (1196879060991941893576957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c66e79b50212308d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-14723816094395565824601 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1338528735854142347691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH5) = N3.frac (-1338528735854142347691) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1338528735854142347691 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196879060991941893576957 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH5)) = N3.frac (1196879060991941893576957) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196879060991941893576957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196879060991941893576957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH5)) = q11EdgeS002G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 4 1 q11EdgeS002G023082P04AtanH5 q11EdgeS002G023082P04AtanH4 q11EdgeS002G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2cd803acb4ecaa6c : q11EdgeS002G023082P04AtanH3 = N3.frac (1447795149523242091229496912782275794026143516965) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanH3_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 3 3 = q11EdgeS002G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH3 = N3.frac (1447795149523242091229496912782275794026143516965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cd803acb4ecaa6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH4 = N3.frac (1196879060991941893576957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c66e79b50212308d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-14723816094395565824601 : Int) * (1196879060991941893576957 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1958069686808689567741131419143889375684146573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH4) = N3.frac (-1958069686808689567741131419143889375684146573) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1958069686808689567741131419143889375684146573 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1447795149523242091229496912782275794026143516965 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH4)) = N3.frac (1447795149523242091229496912782275794026143516965) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1447795149523242091229496912782275794026143516965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1447795149523242091229496912782275794026143516965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH4)) = q11EdgeS002G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 3 2 q11EdgeS002G023082P04AtanH4 q11EdgeS002G023082P04AtanH3 q11EdgeS002G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_654c5f3a7904c702 : q11EdgeS002G023082P04AtanH2 = N3.frac (12261344105828999574022694643991533939441047949761910794227492256759058607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanH2_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 2 4 = q11EdgeS002G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH2 = N3.frac (12261344105828999574022694643991533939441047949761910794227492256759058607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654c5f3a7904c702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH3 = N3.frac (1447795149523242091229496912782275794026143516965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cd803acb4ecaa6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-14723816094395565824601 : Int) * (1447795149523242091229496912782275794026143516965 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-21317069523938146612077572241779134270267865673484382524750230457855965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH3) = N3.frac (-21317069523938146612077572241779134270267865673484382524750230457855965) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-21317069523938146612077572241779134270267865673484382524750230457855965 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12261344105828999574022694643991533939441047949761910794227492256759058607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH3)) = N3.frac (12261344105828999574022694643991533939441047949761910794227492256759058607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12261344105828999574022694643991533939441047949761910794227492256759058607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12261344105828999574022694643991533939441047949761910794227492256759058607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH3)) = q11EdgeS002G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 2 3 q11EdgeS002G023082P04AtanH3 q11EdgeS002G023082P04AtanH2 q11EdgeS002G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73581b03eae22293 : q11EdgeS002G023082P04AtanH1 = N3.frac (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanH1_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 1 5 = q11EdgeS002G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH1 = N3.frac (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73581b03eae22293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH2 = N3.frac (12261344105828999574022694643991533939441047949761910794227492256759058607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654c5f3a7904c702
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-14723816094395565824601 : Int) * (12261344105828999574022694643991533939441047949761910794227492256759058607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-180533775684327231831853354947647312762827860419748001749514223452269408203365060491654441390807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH2) = N3.frac (-180533775684327231831853354947647312762827860419748001749514223452269408203365060491654441390807) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-180533775684327231831853354947647312762827860419748001749514223452269408203365060491654441390807 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH2)) = N3.frac (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH2)) = q11EdgeS002G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 1 4 q11EdgeS002G023082P04AtanH2 q11EdgeS002G023082P04AtanH1 q11EdgeS002G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d77d3534e5cad9d1 : q11EdgeS002G023082P04AtanH0 = N3.frac (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanH0_exact : hsum (-q11EdgeS002G023082P04AtanDown ^ 2) 0 6 = q11EdgeS002G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge8 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (-14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P04AtanH0 = N3.frac (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d77d3534e5cad9d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P04AtanH1 = N3.frac (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73581b03eae22293
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-14723816094395565824601 : Int) * (74217944930178871188330199651091382072806174701223602942897913603420882177712324069328709718607739 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-364257124018643817495995637053670557407180519949228683205680014204953847324992707262405089341778329904505299650398395713 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH1) = N3.frac (-364257124018643817495995637053670557407180519949228683205680014204953847324992707262405089341778329904505299650398395713) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-364257124018643817495995637053670557407180519949228683205680014204953847324992707262405089341778329904505299650398395713 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH1)) = N3.frac (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P04AtanDown ^ 2)) * q11EdgeS002G023082P04AtanH1)) = q11EdgeS002G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P04AtanDown ^ 2) 0 5 q11EdgeS002G023082P04AtanH1 q11EdgeS002G023082P04AtanH0 q11EdgeS002G023082P04AtanH1_exact hBridge33
theorem q11EdgeS002G023082P04AtanP0_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_547c9ac876e0ebca : q11EdgeS002G023082P04AtanP1 = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP1_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP1 = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_547c9ac876e0ebca
  have hBridge2 : q11EdgeS002G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP0 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14723816094395565824601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14723816094395565824601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP0 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 0 q11EdgeS002G023082P04AtanP0 q11EdgeS002G023082P04AtanP1 q11EdgeS002G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08dc1f173440bada : q11EdgeS002G023082P04AtanP2 = N3.frac (216790760381581893745149642178580269096809201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP2_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP2 = N3.frac (216790760381581893745149642178580269096809201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08dc1f173440bada
  have hBridge2 : q11EdgeS002G023082P04AtanP1 = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_547c9ac876e0ebca
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14723816094395565824601 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (216790760381581893745149642178580269096809201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP1 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (216790760381581893745149642178580269096809201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216790760381581893745149642178580269096809201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (216790760381581893745149642178580269096809201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP1 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 1 q11EdgeS002G023082P04AtanP1 q11EdgeS002G023082P04AtanP2 q11EdgeS002G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_44a9c44b0b2e8b34 : q11EdgeS002G023082P04AtanP3 = N3.frac (3191987286822588084200050479159432670550960351975828703091528953801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP3_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP3 = N3.frac (3191987286822588084200050479159432670550960351975828703091528953801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44a9c44b0b2e8b34
  have hBridge2 : q11EdgeS002G023082P04AtanP2 = N3.frac (216790760381581893745149642178580269096809201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08dc1f173440bada
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216790760381581893745149642178580269096809201 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3191987286822588084200050479159432670550960351975828703091528953801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP2 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (3191987286822588084200050479159432670550960351975828703091528953801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3191987286822588084200050479159432670550960351975828703091528953801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3191987286822588084200050479159432670550960351975828703091528953801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP2 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 2 q11EdgeS002G023082P04AtanP2 q11EdgeS002G023082P04AtanP3 q11EdgeS002G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69332cf6fa6d423e : q11EdgeS002G023082P04AtanP4 = N3.frac (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP4_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP4 = N3.frac (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69332cf6fa6d423e
  have hBridge2 : q11EdgeS002G023082P04AtanP3 = N3.frac (3191987286822588084200050479159432670550960351975828703091528953801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44a9c44b0b2e8b34
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3191987286822588084200050479159432670550960351975828703091528953801 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP3 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP3 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 3 q11EdgeS002G023082P04AtanP3 q11EdgeS002G023082P04AtanP4 q11EdgeS002G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_727cba56541c40c6 : q11EdgeS002G023082P04AtanP5 = N3.frac (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP5_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP5 = N3.frac (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_727cba56541c40c6
  have hBridge2 : q11EdgeS002G023082P04AtanP4 = N3.frac (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69332cf6fa6d423e
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46998233786824457640105216117379616133802156027251441558187977445600871321882159398258401 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP4 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP4 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 4 q11EdgeS002G023082P04AtanP4 q11EdgeS002G023082P04AtanP5 q11EdgeS002G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fc1bd9a5d7bc0d0 : q11EdgeS002G023082P04AtanP6 = N3.frac (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanP6_exact : (q11EdgeS002G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P04AtanP6 = N3.frac (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fc1bd9a5d7bc0d0
  have hBridge2 : q11EdgeS002G023082P04AtanP5 = N3.frac (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_727cba56541c40c6
  have hBridge3 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121341732699 : Int) * (121341732699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14723816094395565824601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P04AtanDown ^ 2) = (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanDown) := pow_two q11EdgeS002G023082P04AtanDown
  have hBridge10 : (q11EdgeS002G023082P04AtanDown ^ 2) = N3.frac (14723816094395565824601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691993351038611409656878236358064999440290825789260171197459958498377706291185091203914809492228300354840723001 : Int) * (14723816094395565824601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P04AtanP5 * (q11EdgeS002G023082P04AtanDown ^ 2)) = N3.frac (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P04AtanP5 * (q11EdgeS002G023082P04AtanDown ^ 2)) = q11EdgeS002G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P04AtanDown ^ 2) 5 q11EdgeS002G023082P04AtanP5 q11EdgeS002G023082P04AtanP6 q11EdgeS002G023082P04AtanP5_exact hBridge19
def q11EdgeS002G023082P04AtanSeries : QI := ⟨((171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Rat) / (455 * 2 ^ 520)), ((171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G023082P04AtanShifted : QI := ⟨((171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Rat) / (455 * 2 ^ 520)), ((171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G023082P04AtanPositive : QI := ⟨((43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Rat) / (8678436279296875 * 2 ^ 520)), ((43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G023082P04AtanValue : QI := ⟨((50195504437 : Rat) / 34359738368), ((803128070993 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d401e88ae4060d7c : q11EdgeS002G023082P04AtanSeries.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76f44cce3eb47644 : q11EdgeS002G023082P04AtanSeries.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanSeries_exact : atser q11EdgeS002G023082P04AtanRatio = q11EdgeS002G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P04AtanRatio q11EdgeS002G023082P04AtanDown q11EdgeS002G023082P04AtanUp q11EdgeS002G023082P04AtanH0 q11EdgeS002G023082P04AtanP6 q11EdgeS002G023082P04AtanSeries
    q11EdgeS002G023082P04AtanDown_exact q11EdgeS002G023082P04AtanUp_exact q11EdgeS002G023082P04AtanH0_exact q11EdgeS002G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04AtanDown = N3.frac (121341732699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P04AtanUp = N3.frac (30335433175) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G023082P04AtanH0 = N3.frac (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d77d3534e5cad9d1
  have hBridge7 : q11EdgeS002G023082P04AtanP6 = N3.frac (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fc1bd9a5d7bc0d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121341732699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121341732699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (121341732699 : Int) * (90014488609023156820461175383051745044132522229073594265867397464717712923264449104775182275463045770352105719395763872447 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (10922514015833268214409558677237623782030626470652923721808060882542567005025372681761120012158239486318467751314709879603385005044453 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) = N3.frac (10922514015833268214409558677237623782030626470652923721808060882542567005025372681761120012158239486318467751314709879603385005044453) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121341732699 : Int) * (10188782839237027209439968376338143439493483613396814404996940125128435422861046111310886323826208970143018857859531049589905592347601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) = N3.frac (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat)) = N3.frac (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((10922514015833268214409558677237623782030626470652923721808060882542567005025372681761120012158239486318467751314709879603385005044453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) - ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat))) = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((10922514015833268214409558677237623782030626470652923721808060882542567005025372681761120012158239486318467751314709879603385005044453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1236324563806857644751254532208636037672938768569132908949251438576242224124888091058198968794494603785610266051307491908829237955287860435905099 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (171658619715008882104393046932415944263557297519121252062976934316474499862569870022936239883970397420591197205401901754167834514695606174456879945038474020929 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) + ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat))) = N3.frac (171658619715008882104393046932415944263557297519121252062976934316474499862569870022936239883970397420591197205401901754167834514695606174456879945038474020929) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30335433175 : Int) * 1099511627776 - (121341732699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082P04AtanUp - q11EdgeS002G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((171658619715008882104393046932415944263557297519121252062976934316474499862569870022936239883970397420591197205401901754167834514695606174456879945038474020929 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) + ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P04AtanUp - q11EdgeS002G023082P04AtanDown)) = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P04AtanSeries.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d401e88ae4060d7c
  have hBridge52 : q11EdgeS002G023082P04AtanSeries.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76f44cce3eb47644
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) - ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat))) = q11EdgeS002G023082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanH0) + ((q11EdgeS002G023082P04AtanDown * q11EdgeS002G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P04AtanUp - q11EdgeS002G023082P04AtanDown)) = q11EdgeS002G023082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bc031ea39d04d3ae : q11EdgeS002G023082P04AtanShifted.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1eae49ef15a89336 : q11EdgeS002G023082P04AtanShifted.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanShifted_exact : atanS q11EdgeS002G023082P04AtanReduced = q11EdgeS002G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P04AtanReduced q11EdgeS002G023082P04AtanRatio q11EdgeS002G023082P04AtanIndex q11EdgeS002G023082P04AtanSeries q11EdgeS002G023082P04AtanShifted
    q11EdgeS002G023082P04AtanIndex_exact q11EdgeS002G023082P04AtanRatio_exact q11EdgeS002G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04AtanSeries.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d401e88ae4060d7c
  have hBridge5 : q11EdgeS002G023082P04AtanSeries.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76f44cce3eb47644
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P04AtanSeries.lo) = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P04AtanSeries.hi) = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P04AtanShifted.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc031ea39d04d3ae
  have hBridge17 : q11EdgeS002G023082P04AtanShifted.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eae49ef15a89336
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P04AtanSeries.lo) = q11EdgeS002G023082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P04AtanSeries.hi) = q11EdgeS002G023082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb8e01a174c3806f : q11EdgeS002G023082P04AtanPositive.lo = N3.frac (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52245abbf8f076be : q11EdgeS002G023082P04AtanPositive.hi = N3.frac (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P04AtanPositive_exact : atanP q11EdgeS002G023082P04AtanMagnitude = q11EdgeS002G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P04AtanMagnitude q11EdgeS002G023082P04AtanReduced q11EdgeS002G023082P04AtanShifted q11EdgeS002G023082P04AtanPositive
    q11EdgeS002G023082P04AtanReduced_exact q11EdgeS002G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04AtanMagnitude = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (8253516274307345954459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7342660999757345954458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P04AtanShifted.lo = N3.frac (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc031ea39d04d3ae
  have hBridge24 : q11EdgeS002G023082P04AtanShifted.hi = N3.frac (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eae49ef15a89336
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (171658619716429277694786823397694571003113188188236864217889496190115416279199414164099233241125136697485086052279623007828074528113035003390956114852836051009 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P04AtanShifted.hi) = N3.frac (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (171658619714922339384926566897283356446302692996484146349177095012848052261869533067247497717596323492775582583136909035544242990261988127800009794807960663999 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P04AtanShifted.lo) = N3.frac (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P04AtanPositive.lo = N3.frac (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8e01a174c3806f
  have hBridge46 : q11EdgeS002G023082P04AtanPositive.hi = N3.frac (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52245abbf8f076be
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P04AtanShifted.hi) = q11EdgeS002G023082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P04AtanShifted.lo) = q11EdgeS002G023082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P04AtanValue_exact : atanI q11EdgeS002G023082P04AtanArgument = q11EdgeS002G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P04AtanArgument q11EdgeS002G023082P04AtanMagnitude q11EdgeS002G023082P04AtanPositive q11EdgeS002G023082P04AtanValue
    q11EdgeS002G023082P04AtanMagnitude_exact q11EdgeS002G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04AtanArgument = N3.frac (8253516274307345954459) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (8253516274307345954459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8253516274307345954459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P04AtanPositive.lo = N3.frac (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8e01a174c3806f
  have hBridge10 : q11EdgeS002G023082P04AtanPositive.hi = N3.frac (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52245abbf8f076be
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1606256141984 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23959106825767373853332464591670979080800013163533796478290439009393409504882562949892035278762609709030080455547789584247038503771789910230081864223868182627401502522605568 rfl
  have hInt13 : (43516524145472255243754042038378882744225427606829130512982442121199258330185829547653081067650184681762139074884196076338801859849072456629644797102042047452849076382906243 : Int) * 1099511627776 < ((1606256141984 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5828747706087517163787561649460173204371429455458093106007512440281408042399975499545722561403118121042988370013007061936838530795767166555207736839453417372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P04AtanPositive.lo) = N3.frac (1606256141984) 1099511627776 := root129_rdn_cert (1606256141984 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1606256141986 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25774039361673511361088580987285864599144268045458377537268322841300042820919021003291412617039409046334447754273932857797308624082056287612289848028411735210893466849509375 rfl
  have hInt17 : (43516524145500997811153428708278056158600778699181192788932995706846467000239618367570288611874802581923861545365975528253980274996069075884866594690286544167380077610879101 : Int) * 1099511627776 ≤ (1606256141986 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4013815170181379656031445253845287686027174573533512047029628608374774726363517446146345223126318783738621071286863788386568410485500789172999753034909864789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G023082P04AtanPositive.hi) = N3.frac (1606256141986) 1099511627776 := root129_rup_cert (1606256141986 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P04AtanValue.lo = N3.frac (50195504437) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G023082P04AtanValue.hi = N3.frac (803128070993) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606256141984 : Int) * 34359738368 = (50195504437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P04AtanPositive.lo) = q11EdgeS002G023082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606256141986 : Int) * 549755813888 = (803128070993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P04AtanPositive.hi) = q11EdgeS002G023082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P04 : EV := ⟨⟨((-609297762619 : Rat) / 1099511627776), ((-19040555033 : Rat) / 34359738368)⟩, ⟨((550795823625 : Rat) / 1099511627776), ((550795824577 : Rat) / 1099511627776)⟩, ⟨((50195504437 : Rat) / 34359738368), ((803128070993 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G023082P04AtU_exact : edge q11EdgeS002G023082P04U q11EdgeS002G023082Y = q11EdgeS002G023082P04 := by
  refine q11Edge082_exact q11EdgeS002G023082P04U q11EdgeS002G023082Y q11EdgeS002G023082P04LogArgument q11EdgeS002G023082P04AtanArgument q11EdgeS002G023082P04LogValue q11EdgeS002G023082P04AtanValue q11EdgeS002G023082P04
    q11EdgeS002G023082P04LogArgument_exact q11EdgeS002G023082P04AtanArgument_exact q11EdgeS002G023082P04LogValue_exact q11EdgeS002G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P04U = N3.frac (8253516274307345954459) (5031641552646805205000) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (5031641552646805205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031641552646805204999 rfl
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (8253516274307345954459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8253516274307345954459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P04LogValue.lo = N3.frac (550795823625) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082P04LogValue.hi = N3.frac (550795824577) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (550795823625 : Int) * (1099511627776 : Int) = (550795823625 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) = N3.frac (550795823625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (550795824577 : Int) * (1099511627776 : Int) = (550795824577 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) = N3.frac (550795824577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P04AtanValue.lo = N3.frac (50195504437) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G023082P04AtanValue.hi = N3.frac (803128070993) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((550795823625 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548715804151 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548715804151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8253516274307345954459 : Int) * (-548715804151 : Int) * (5532348393936048792155539374080000 : Int) = (-4528834819529920835927526809159309 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4528834819529920835927526809159309) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270134198922658632429469696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (50195504437 : Int) * (270134198922658632429469696 : Int) = (71438812461155278403671875 : Int) * 1006328310529361041 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.lo) = N3.frac (71438812461155278403671875) (270134198922658632429469696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270134198922658632429469696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4528834819529920835927526809159309 : Int) * 270134198922658632429469696 + (71438812461155278403671875 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-3065767940325460734220326809159309 : Int) * 5532348393936048792155539374080000 * 270134198922658632429469696 := rfl
  have hBridge57 : ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.lo)) = N3.frac (-3065767940325460734220326809159309) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((550795824577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548715803199 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548715803199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8253516274307345954459 : Int) * (-548715803199 : Int) * (5532348393936048792155539374080000 : Int) = (-4528834811672573342786933460514341 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4528834811672573342786933460514341) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (803128070993 : Int) * (4322147182762538118871515136 : Int) = (1143020999379907665825234375 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.hi) = N3.frac (1143020999379907665825234375) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4528834811672573342786933460514341 : Int) * 4322147182762538118871515136 + (1143020999379907665825234375 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-3065767932466291530530633460514341 : Int) * 5532348393936048792155539374080000 * 4322147182762538118871515136 := rfl
  have hBridge77 : ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.hi)) = N3.frac (-3065767932466291530530633460514341) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-609297762619 : Int) * 5532348393936048792155539374080000 ≤ (-3065767940325460734220326809159309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3330392929823862708659736822153216 rfl
  have hInt80 : (-3065767940325460734220326809159309 : Int) * 1099511627776 < ((-609297762619 : Int)+1) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2201955464112186083495802551926783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.lo))) = N3.frac (-609297762619) 1099511627776 := root129_rdn_cert (-609297762619 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-609297761056 : Int)-1) * 5532348393936048792155539374080000 < (-3065767932466291530530633460514341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3050125717580088324616284100624383 rfl
  have hInt84 : (-3065767932466291530530633460514341 : Int) * 1099511627776 ≤ (-609297761056 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2482222676355960467539255273455616 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.hi))) = N3.frac (-609297761056) 1099511627776 := root129_rup_cert (-609297761056 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P04.g.lo = N3.frac (-609297762619) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-609297762619 : Int) * 1099511627776 = (-609297762619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.lo))) = q11EdgeS002G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P04.g.hi = N3.frac (-19040555033) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-609297761056 : Int) * 34359738368 = (-19040555033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P04AtanValue.hi))) = q11EdgeS002G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P04.l.lo = N3.frac (550795823625) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (550795823625 : Int) * 1099511627776 = (550795823625 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.lo) = q11EdgeS002G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P04.l.hi = N3.frac (550795824577) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (550795824577 : Int) * 1099511627776 = (550795824577 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P04LogValue.hi) = q11EdgeS002G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P04.a.lo = N3.frac (50195504437) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50195504437 : Int) * 34359738368 = (50195504437 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G023082P04AtanValue.lo = q11EdgeS002G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P04.a.hi = N3.frac (803128070993) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803128070993 : Int) * 549755813888 = (803128070993 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G023082P04AtanValue.hi = q11EdgeS002G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P04_exact : edge (q11EdgeS002G023082X - pinnedEdge 4) q11EdgeS002G023082Y = q11EdgeS002G023082P04 := by
  rw [q11EdgeS002G023082P04U_exact]
  exact q11EdgeS002G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
